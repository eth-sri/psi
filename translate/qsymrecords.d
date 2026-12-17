// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymrecords;

mixin template QRecords(){
	import ast.declaration, ast.expression, ast.semantic_, ast.type;
	import std.exception : enforce;
	import std.conv : text;

	private bool[DatDecl] expandingRecords;
	private FunctionDef activeConstructor;
	private Env[string] constructorEnvironments;

	private AggregateTy recordOf(Expression ty){
		if(auto inst=cast(CallExp)ty) if(inst.isSquare) ty=inst.e;
		if(auto nominal=cast(Identifier)ty) if(auto d=cast(DatDecl)nominal.meaning)
			return isPreludeSymbol(d)=="Distribution"?null:d.dtype;
		return cast(AggregateTy)ty;
	}

	// The nominal declaration gives fields their identities. Bind its own
	// parameter declarations at each instantiation before translating fields.
	private Env recordEnv(Expression ty,Env env,Env argumentEnv){
		auto inst=cast(CallExp)ty;
		if(!inst || !inst.isSquare) return env;
		auto nominal=recordOf(ty);
		if(!nominal || !nominal.decl.hasParams) return env;
		auto decl=nominal.decl;
		auto actuals=decl.getSubst(inst.arg);
		auto inner=env.dup;
		foreach(param;decl.params){
			auto actual=actuals[param.getId];
			enforce(cast(TypeTy)param.vtype,"qsym dat instantiation requires type parameters");
			auto arg=typeName(actual,argumentEnv);
			inner[param]=arg;
			if(param.name && param.name.meaning) inner[param.name.meaning]=arg;
		}
		return inner;
	}

	private Env recordEnv(Expression ty,Env env){ return recordEnv(ty,env,env); }

    private string recordConstructor(FunctionDef fd, FunTy signature, Env env){
        auto bound=splitValue(fd,env);
        if(auto lexical=bound in constructorEnvironments)
            return functionValue(fd,recordEnv(signature.cod,*lexical,env));
        return functionValue(fd,recordEnv(signature.cod,env));
    }

    private string captureConstructor(DatDecl d,Env env){
        if(!d.hasParams) return functionValue(d.constructor,env);
        auto handle="%constructor"~fresh();
        constructorEnvironments[handle]=env.dup;
        return handle;
    }

	private VarDecl[] recordFields(AggregateTy ty){
		VarDecl[] fields;
		void collect(Expression s){
			if(auto d=cast(VarDecl)s) fields~=d;
			else if(auto c=cast(CommaExp)s){ collect(c.e1); collect(c.e2); }
			else enforce(cast(FunctionDef)s || cast(DatDecl)s,"unsupported dat member: "~s.toString());
		}
		foreach(s;ty.decl.body_.s) collect(s);
		return fields;
	}

	// A local type closes over its lexical bindings when its declaration runs.
	// Its instances carry that tuple, so a method can still use it after escape.
	private Declaration[] recordCaptures(AggregateTy ty){
		import ast.scope_ : NestedScope;
		import std.algorithm : canFind;
		Declaration[] slots;
		if(auto outer=isInDataScope(ty.decl.scope_)){
			// A nested constructor may run while its parent is still initializing
			// the field which will hold the child. Capture the referenced bindings,
			// as for a closure, without demanding the parent's future value.
			VarDecl[] fields;
			DatDecl[] parents;
			for(auto scope_=outer;scope_;scope_=isInDataScope(scope_.decl.scope_)){
				fields~=recordFields(scope_.decl.dtype);
				parents~=scope_.decl;
			}
			bool whole;
			bool[Expression] seen;
			void visit(Expression e){
				if(!e || e in seen) return;
				seen[e]=true;
				if(auto id=cast(Identifier)e) if(id.meaning){
					auto source=id.meaning.canonicalSource;
					foreach(field;fields) if(source is field && !slots.canFind(field)) slots~=field;
					if(auto fun=cast(FunctionDef)source) foreach(parent;parents)
						if(fun.scope_ is parent.body_.ascope_) whole=true;
				}
				if(auto fun=cast(FunctionDef)e) visit(fun.body_);
				else if(auto dat=cast(DatDecl)e) foreach(member;dat.body_.s) visit(member);
				else foreach(c;e.components) visit(c);
			}
			visit(ty.decl);
			if(whole) return [cast(Declaration)ty.decl.context];
		}
		foreach(d;ty.decl.capturedDecls){
			if(!cast(NestedScope)d.scope_) continue;
			if(auto nested=cast(DatDecl)d.canonicalSource){
				enforce(!!nested.constructor,"captured PSI dat requires a constructor");
				if(!slots.canFind(nested.constructor)) slots~=nested.constructor;
			}else if(!slots.canFind(d)) slots~=d;
		}
		return slots;
	}

	private Env openRecord(AggregateTy ty,string value,Env env){
		auto opened=env.dup;
		auto fields=recordFields(ty);
		foreach(i,d;recordCaptures(ty)){
			auto captured=text("get(",value,",",fields.length+i,")");
			if(d is ty.decl.context){
				auto outer=isInDataScope(ty.decl.scope_).decl.dtype;
				opened=openRecord(outer,captured,opened);
			}
			opened[d]=captured;
		}
		foreach(i,d;fields) opened[d]=projectRecord(ty,value,i,env);
		return opened;
	}

	private string projectRecord(AggregateTy ty,string value,size_t slot,Env env){
		auto family=pathFamily(ty);
		return family.length?pathField(ty,family,value,slot,env):text("get(",value,",",slot,")");
	}

	private string constructRecord(AggregateTy ty,string[] fields,Env env){
		auto family=pathFamily(ty);
		if(family.length) return packNode(ty,family,fields,env);
		return "("~tupleValue(fields)~":"~typeName(ty,env)~")";
	}

	private string recordType(AggregateTy ty, Env env){
		enforce(ty.decl !in expandingRecords,"recursive dat representation: "~ty.decl.getName);
		expandingRecords[ty.decl]=true;
		scope(exit) expandingRecords.remove(ty.decl);
		auto family=pathFamily(ty);
		if(family.length) return familyType(family,env);
		string[] types;
		foreach(field;recordFields(ty)) types~=typeName(field.vtype,env);
		foreach(d;recordCaptures(ty)){
			auto slotType=d is ty.decl.context?isInDataScope(ty.decl.scope_).decl.dtype:typeForDecl(d);
			types~=typeName(slotType,env);
		}
		return types.length==1?"("~types[0]~")^1":packType(types);
	}

	private size_t fieldNumber(FieldExp access){
		auto ty=recordOf(access.e.type);
		foreach(i,d;recordFields(ty)) if(d is access.f.meaning) return i;
		throw new Exception("unknown field in qsym record: "~access.toString());
	}

	private bool isReceiver(Expression e, VarDecl receiver){
		if(auto a=cast(TypeAnnotationExp)e) return isReceiver(a.e,receiver);
		auto id=cast(Identifier)e;
		// The type checker gives 'this' a new declaration after each field update.
		return receiver && id && id.meaning && id.meaning.getId==receiver.getId &&
			id.meaning.scope_ && id.meaning.scope_.getFunction() is receiver.scope_.getFunction();
	}

	private bool writesReceiver(Expression lhs, VarDecl receiver){
		if(auto a=cast(TypeAnnotationExp)lhs) return writesReceiver(a.e,receiver);
		if(auto choice=cast(IteExp)lhs){
			foreach(arm;[choice.then,choice.othw])
				if(arm && arm.s.length && writesReceiver(arm.s[$-1],receiver)) return true;
			return false;
		}
		if(auto f=cast(FieldExp)lhs) return writesReceiver(f.e,receiver);
		if(auto i=cast(IndexExp)lhs) return writesReceiver(i.e,receiver);
		if(auto t=cast(TupleExp)lhs) foreach(x;t.e) if(writesReceiver(x,receiver)) return true;
		return isReceiver(lhs,receiver);
	}

	private bool[FunctionDef] receiverEffects;
	private bool changesReceiver(FunctionDef method){
		if(auto cached=method in receiverEffects) return *cached;
		// A call on a child can update this record only if some reachable
		// method actually writes. Visiting a recursive cycle alone is pure.
		FunctionDef[] pending=[method];
		bool[FunctionDef] seen;
		while(pending.length){
			auto current=pending[$-1];
			pending.length--;
			if(current in seen) continue;
			seen[current]=true;
			bool writes(Expression e){
				if(!e || cast(FunctionDef)e || cast(LambdaExp)e) return false;
				if(auto a=cast(AAssignExp)e) if(writesReceiver(a.e1,current.context)) return true;
				if(auto called=receiverMethod(e)){
					auto receiver=(cast(FieldExp)(cast(CallExp)e).e).e;
					if(writesReceiver(receiver,current.context)) pending~=called;
				}
				foreach(c;e.components) if(writes(c)) return true;
				return false;
			}
			if(writes(current.body_)) return receiverEffects[method]=true;
		}
		return receiverEffects[method]=false;
	}

	private FunctionDef updatingMethod;
	private string[Expression] methodOperands;
	private Expression stateAnswer;
	private string[FunctionDef] recursiveMethods;
	private string[][FunctionDef] methodTypeArguments;
	private bool[FunctionDef] smallerMethodCalls;
	private string[FunctionDef] methodReceivers;
	private alias ValueState = string delegate(string,Env);

	private FunctionDef receiverMethod(Expression e){
		auto call=cast(CallExp)e;
		auto field=call?cast(FieldExp)call.e:null;
		auto method=field && recordOf(field.e.type)?cast(FunctionDef)field.f.meaning:null;
		return method && !method.isConstructor?method:null;
	}

	private bool hasReceiverCall(Expression e){
		return containsInScope(e,(Expression a){
			auto method=receiverMethod(a);
			return method && changesReceiver(method);
		});
	}

	private Declaration rootOfAddress(Expression e){
		if(auto i=cast(Identifier)e) return i.meaning;
		if(auto f=cast(FieldExp)e) return rootOfAddress(f.e);
		if(auto sub=cast(IndexExp)e) return rootOfAddress(sub.e);
		if(auto ann=cast(TypeAnnotationExp)e) return rootOfAddress(ann.e);
		return null;
	}

	// Method calls mutate storage even when PSI's classical type checker did
	// not need to split the declaration. Include those roots at control joins.
	private Declaration[] receiverRoots(Expression body, Env outer){
		import std.algorithm : canFind;
		Declaration[] roots;
		void address(Expression a){
			if(auto branch=cast(IteExp)a){
				foreach(b;[branch.then,branch.othw]) if(b && b.s.length) address(b.s[$-1]);
			}else{
				auto d=rootOfAddress(a);
				while(d && d !in outer) d=d.splitFrom;
				if(d && !roots.canFind(d)) roots~=d;
			}
		}
		containsInScope(body,(Expression e){
			if(auto f=receiverMethod(e)) if(changesReceiver(f))
				address((cast(FieldExp)(cast(CallExp)e).e).e);
			if(auto write=cast(AAssignExp)e) if(cast(FieldExp)write.e1 || cast(IndexExp)write.e1){
				address(write.e1);
				if(updatingMethod && writesReceiver(write.e1,updatingMethod.context) &&
					updatingMethod.context in outer && !roots.canFind(updatingMethod.context)) roots~=updatingMethod.context;
			}
			return false;
		});
		return roots;
	}

	private Expression methodResultType(FunctionDef fd){
		return tupleTy([fd.ret.eval(), fd.context.vtype.eval()]);
	}

	// A direct call returns one joint draw of the result and new receiver.
	// A first-class method projects the result at its captured receiver.
	private string methodFunction(FunctionDef fd, Env captured,Expression actual=null,bool smaller=false){
		string[] argumentsAtType;
		foreach(p;recordOf(fd.context.vtype).decl.params) argumentsAtType~=splitValue(p,captured);
		if(auto refName=fd in recursiveMethods){
			enforce(argumentsAtType==methodTypeArguments[fd],"recursive method changes its type instantiation: "~fd.getName);
			recursive[*refName]=true;
			if(!smaller) smallerMethodCalls[fd]=false;
			return *refName;
		}
		auto self=fresh(), arg=fresh();
		recursiveMethods[fd]=self;
		smallerMethodCalls[fd]=true;
		methodTypeArguments[fd]=argumentsAtType;
		recursive[self]=false;
		scope(exit){ recursiveMethods.remove(fd); methodTypeArguments.remove(fd); smallerMethodCalls.remove(fd); methodReceivers.remove(fd); recursive.remove(self); }
		auto arguments="get("~arg~",0)", receiver="get("~arg~",1)";
		methodReceivers[fd]=receiver;
		auto inner=openRecord(recordOf(fd.context.vtype),receiver,captured);
		foreach(i,p;fd.params)
			inner[p]=fd.isTuple && fd.params.length==1?"get("~arguments~",0)":argAt(arguments,i,fd.params.length);
		inner[fd.context]=receiver;
		if(fd.contextVal) inner[fd.contextVal]=receiver;
		auto dom=packType([typeName(fd.ftype.dom,captured),typeName(fd.context.vtype,captured)]);
		auto oldMethod=updatingMethod, oldAnswer=answerType;
		scope(exit){ updatingMethod=oldMethod; answerType=oldAnswer; }
		auto mutates=changesReceiver(fd);
		updatingMethod=mutates?fd:null;
		answerType=typeName(mutates?methodResultType(fd):fd.ret,inner);
		auto computed=functionBody(fd,inner);
		auto body="λ("~arg~":"~dom~")."~computed;
		auto kind=recordOf(fd.context.vtype);
		auto family=pathFamily(kind);
		if(recursive[self] && smallerMethodCalls[fd] && usesHeight(family)){
			auto input=fresh();
			auto count=recordHeight("get("~input~",1)",kind,family);
			auto ftype="("~dom~"→"~kernelType(answerType)~")";
			return "(λ("~input~":"~dom~")."~stagedCall(self,body,ftype,answerType,dom,count,input)~")";
		}
		return recursive[self]?sourceFixed(self,body,answerType,dom):"("~body~")";
	}

	private string readOnlyCall(CallExp call, FunctionDef method, Env env){
		if(method.isSquare || changesReceiver(method)) return null;
		auto access=cast(FieldExp)call.e;
		auto family=pathFamily(recordOf(access.e.type));
		auto smaller=family.length && method in recursiveMethods && smallerReceiver(access.e,method,family,env);
		auto fun=methodFunction(method,recordEnv(access.e.type,env),call.arg,smaller);
		return bindValue(access.e,env,(string receiver)=>
			bindAs(call.arg,(cast(FunTy)access.type).dom,env,(string x)=>fun~"("~pack([x,receiver])~")"));
	}

	private string methodCallState(CallExp call, FunctionDef method, Env env, ValueState next){
		auto selector=cast(FieldExp)call.e;
		auto methodEnv=recordEnv(selector.e.type,env);
		auto pair=typeName(methodResultType(method),methodEnv);
		auto fun=methodFunction(method,methodEnv);
		string invoke(string receiver,string arg,string delegate(string,string) finish){
			return sequence(fun~"("~pack([arg,receiver])~")",pair,answerType,
				(string row)=>finish("get("~row~",0)","get("~row~",1)"));
		}
		string at(Expression address,Env before,ValueState resume){
			if(auto branch=cast(IteExp)address){
				string select(CompoundExp arm,Env entry){
					enforce(arm && arm.s.length,"empty PSI receiver branch");
					return statements(arm.s[0..$-1],enterBlock(arm,entry),stateAnswer,
						(Env local)=>at(arm.s[$-1],local,(string v,Env after)=>resume(v,leaveBlock(arm,entry,after))));
				}
				return stateValue(branch.cond,before,(string guard,Env entry)=>
					"(if "~guard~" then "~select(branch.then,entry)~" else "~select(branch.othw,entry)~")");
			}
			if(!rootOfAddress(address))
				return stateValue(address,before,(string tmp,Env entry)=>stateValue(call.arg,entry,(string actual,Env after)=>
					invoke(tmp,coerceValue(actual,call.arg.type,(cast(FunTy)selector.type).dom,after),(string v,string _)=>resume(v,after))));
			Expression[] indices;
			void path(Expression a){
				if(auto idx=cast(IndexExp)a){ path(idx.e); indices~=idx.a; }
				if(auto field=cast(FieldExp)a) path(field.e);
				if(auto ann=cast(TypeAnnotationExp)a) path(ann.e);
			}
			path(address);
			// Select the location once (including a stochastic subscript).
			// The method receives its contents after evaluation of the arguments.
			string locate(size_t j,Env entry){
				if(j<indices.length){
					auto index=indices[j];
					return stateValue(index,entry,(string v,Env after){
						auto saved=methodOperands.get(index,null);
						methodOperands[index]=v;
						scope(exit){ if(saved) methodOperands[index]=saved; else methodOperands.remove(index); }
						return locate(j+1,after);
					});
				}
				string value;
				string storeCall(string receiver,string arg,WriteBack store){
					return invoke(receiver,arg,(string v,string changed){value=v; return store(changed);});
				}
				return withAddress(address,null,entry,(Env stored)=>resume(value,stored),
					(string receiver,Expression from,Expression to,WriteBack store)=>stateValue(call.arg,entry,(string actual,Env after){
						auto arg=coerceValue(actual,call.arg.type,(cast(FunTy)selector.type).dom,after);
						if(after==entry) return storeCall(receiver,arg,store);
						return withAddress(address,null,after,(Env stored)=>resume(value,stored),
							(string latest,Expression _,Expression ignored,WriteBack write)=>storeCall(latest,arg,write));
					}));
			}
			return locate(0,before);
		}
		return at(selector.e,env,next);
	}

	// A concatenation can consume vectors stored as rows as well as
	// native values. Respect the left-to-right evaluation of operands,
	// including when a receiver update has already bound one of them.
	private string operandValue(Expression parent,Expression e,Env env,ValueState next){
		if(cast(CatExp)parent && e !in methodOperands && rowType(projectedType(parent,env)))
			if(auto row=storeSizedVector(e,env,next)) return row;
		return stateValue(e,env,next);
	}

	private string stateValue(Expression e,Env env,ValueState next){
		if(auto cached=e in methodOperands) return next(*cached,env);
		if(auto call=cast(CallExp)e) if(hasReceiverCall(call.arg)){
			auto kind=isBuiltInCall(call);
			if(kind==BuiltIn.Expectation || kind==BuiltIn.Marginal)
				return queryValue(call,env,(string result,Env after)=>
					sequence(point(result),typeName(call.type,after),answerType,(string v)=>next(v,after)));
		}
		if(!hasReceiverCall(e)) return bindValue(e,env,(string v)=>next(v,env));
		if(auto method=receiverMethod(e)) if(changesReceiver(method))
			return methodCallState(cast(CallExp)e,method,env,next);
		if(auto le=cast(LetExp)e)
			return statements(le.s.s,enterBlock(le.s,env),stateAnswer,(Env updated)=>stateValue(le.e,updated,next));
		if(auto i=cast(IteExp)e){
			string branch(CompoundExp b,Env current){
				enforce(b && b.s.length,"empty expression branch");
				return statements(b.s[0..$-1],enterBlock(b,current),stateAnswer,(Env updated)=>
					stateValue(b.s[$-1],updated,(string v,Env after)=>next(coerceValue(v,b.s[$-1].type,e.type,after),leaveBlock(b,current,after))));
			}
			return stateValue(i.cond,env,(string c,Env current)=>"(if "~c~" then "~withRankGuard(i.cond,true,current,()=>branch(i.then,current))~" else "~withRankGuard(i.cond,false,current,()=>branch(i.othw,current))~")");
		}
		if(auto b=cast(ABinaryExp)e) if(cast(AndThenExp)b || cast(OrElseExp)b)
			return stateValue(b.e1,env,(string c,Env current){
				auto rhs=stateValue(b.e2,current,next);
				return cast(AndThenExp)b?"(if "~c~" then "~rhs~" else "~next("false",current)~")"
					:"(if "~c~" then "~next("true",current)~" else "~rhs~")";
			});
		Expression[] inputs;
		if(auto b=cast(ABinaryExp)e) inputs=[b.e1,b.e2];
		else if(auto u=cast(AUnaryExp)e) inputs=[u.e];
		else if(auto a=cast(TypeAnnotationExp)e) inputs=[a.e];
		else if(auto t=cast(TupleExp)e) inputs=t.e;
		else if(auto v=cast(VectorExp)e) inputs=v.e;
		else if(auto i=cast(IndexExp)e) inputs=[i.e,i.a];
		else if(auto f=cast(FieldExp)e) inputs=[f.e];
		else if(auto c=cast(CallExp)e){
			enforce(!isBuiltInCall(c),"mutable PSI argument to a builtin requires stateful evaluation");
			inputs=[c.e,c.arg];
		}else throw new Exception("unsupported expression containing a mutable method call: "~e.toString());
		string operands(size_t i,Env current){
			if(i==inputs.length) return bindValue(e,current,(string v)=>next(v,current));
			auto operand=inputs[i];
			return operandValue(e,operand,current,(string v,Env after){
				auto previous=methodOperands.get(operand,null);
				methodOperands[operand]=v;
				scope(exit){ if(previous) methodOperands[operand]=previous; else methodOperands.remove(operand); }
				return operands(i+1,after);
			});
		}
		return operands(0,env);
	}

	private string initializedRecord(FunctionDef fd, Env env){
		auto record=recordOf(fd.ret);
		string[] fields;
		foreach(d;recordFields(record)){
			auto value=d in env;
			enforce(value !is null,"dat constructor uses this before field "~d.getName~" is initialized");
			fields~=*value;
		}
		foreach(d;recordCaptures(record)){
			auto value=splitValue(d,env);
			enforce(value.length,"missing PSI record capture: "~d.getName);
			fields~=value;
		}
		return constructRecord(record,fields,env);
	}

	private string recordExpression(Expression e, Env env){
		if(activeConstructor && isReceiver(e,activeConstructor.thisVar)) return point(initializedRecord(activeConstructor,env));
		auto access=cast(FieldExp)e;
		if(!access || !recordOf(access.e.type)) return null;
		if(auto field=cast(VarDecl)access.f.meaning){
			if(activeConstructor && isReceiver(access.e,activeConstructor.thisVar)){
				auto value=field in env;
				enforce(value !is null,"dat constructor reads uninitialized field "~field.getName);
				return point(*value);
			}
			auto i=fieldNumber(access);
			return bindValue(access.e,env,(string record)=>point(projectRecord(recordOf(access.e.type),record,i,recordEnv(access.e.type,env))));
		}
		if(auto method=cast(FunctionDef)access.f.meaning){
			enforce(!!method.context,"method requires a receiver");
			if(!method.isConstructor && changesReceiver(method)){
				auto methodEnv=recordEnv(access.e.type,env);
				auto fun=methodFunction(method,methodEnv);
				auto x=fresh();
				auto result=typeName(method.ftype.cod,methodEnv);
				auto pair=typeName(methodResultType(method),methodEnv);
				return bindValue(access.e,env,(string captured)=>point("(λ("~x~":"~typeName(method.ftype.dom,methodEnv)~")."~
					sequence(fun~"("~pack([x,captured])~")",pair,result,(string p)=>point("get("~p~",0)"))~")"));
			}
			if(!method.isSquare && !method.isConstructor){
				auto methodEnv=recordEnv(access.e.type,env);
				auto fun=methodFunction(method,methodEnv);
				auto arg=fresh();
				return bindValue(access.e,env,(string receiver)=>point("(λ("~arg~":"~typeName(method.ftype.dom,methodEnv)~
					")."~fun~"("~pack([arg,receiver])~"))"));
			}
			return bindValue(access.e,env,(string receiver){
				auto captured=openRecord(recordOf(access.e.type),receiver,recordEnv(access.e.type,env));
				captured[method.context]=receiver;
				if(method.contextVal) captured[method.contextVal]=receiver;
				return point(functionValue(method,captured));
			});
		}
		throw new Exception("unsupported qsym record selector: "~access.toString());
	}

	// During construction an uninitialized field has no target term. Evaluate
	// initializers in source order and form the product only once every field
	// is available, including when a later initializer reads an earlier field.
	private string constructorBody(FunctionDef fd, Env env, FunctionDef callingMethod){
		if(auto parent=isInDataScope(recordOf(fd.ret).decl.scope_)){
			auto receiver=splitValue(fd.context,env);
			if(!receiver && callingMethod && recordOf(callingMethod.context.vtype) is parent.decl.dtype)
				receiver=splitValue(callingMethod.context,env);
			if(receiver){
				env=openRecord(parent.decl.dtype,receiver,env);
				env[fd.context]=receiver;
			}
		}
		auto previous=activeConstructor;
		activeConstructor=fd;
		scope(exit) activeConstructor=previous;
		string initialize(Expression[] stmts, Env current, Fallthrough done){
			if(!stmts.length) return done(current);
			auto s=stmts[0];
			auto rest=(Env after)=>initialize(stmts[1..$],after,done);
			if(auto b=cast(CompoundExp)s){
				return initialize(b.s,enterBlock(b,current),(Env inner){
					auto after=leaveBlock(b,current,inner);
					foreach(d;recordFields(recordOf(fd.ret))) if(auto v=d in inner) after[d]=*v;
					return rest(after);
				});
			}
			if(auto a=cast(AssignExp)s) if(writesReceiver(a.e1,fd.thisVar))
				return stateValue(a.e2,current,(string value,Env after)=>
					bindPattern(a.e1,value,a.e2.type,a,after,rest));
			if(auto a=cast(AAssignExp)s)
				enforce(!writesReceiver(a.e1,fd.thisVar),"qsym constructor requires direct field initialization");
			if(auto r=cast(ReturnExp)s){
				enforce(isReceiver(r.e,fd.thisVar),"qsym dat constructor must return its initialized receiver");
				return point(initializedRecord(fd,current));
			}
			enforce(!cast(IteExp)s && !cast(ForExp)s && !cast(WhileExp)s && !cast(RepeatExp)s,
				"qsym dat constructor requires straight-line initialization");
			return statement(s,current,fd.ret,rest);
		}
		return initialize(fd.body_.s,enterBlock(fd.body_,env),
			(Env current)=>point(initializedRecord(fd,current)));
	}
}
