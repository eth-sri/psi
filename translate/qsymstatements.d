// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymstatements;

mixin template QStatements(){
	import qsymobserve : QObserve;
	import qsymqueries : QueryVisit;
	mixin QObserve!();
	import qsymthresholds : QThresholds;
	mixin QThresholds!();
	import qsymcrossing : QCrossing;
	mixin QCrossing!();
	import qsymgeometric : QGeometricQueries;
	mixin QGeometricQueries!();
	import qsymarrayloops : QArrayLoops;
	mixin QArrayLoops!();
	import ast.expression, ast.declaration, ast.type, ast.scope_, ast.lexer;
	import ast.semantic_ : definitelyReturns, isOpAssignExp, typeForDecl;
	import std.exception : enforce;
	import std.conv : text;

	private alias Fallthrough = string delegate(Env);
	private alias LoopTest = string delegate(Env, string, Fallthrough, Fallthrough);

	// A PSI identifier may be split on entering a branch, then merged at its exit.
	// Closures capture a value in the environment at their point of declaration.
	private string splitValue(Declaration d, Env env){
		for(; d; d=d.splitFrom)
			if(auto value=d in env) return *value;
		return null;
	}

	private Env enterBlock(CompoundExp b, Env env){
		if(!b.blscope_) return env;
		auto inner=env.dup;
		foreach(d;b.blscope_.splitVars)
			if(auto value=splitValue(d,env)) inner[d]=value;
		return inner;
	}

	private Env leaveBlock(CompoundExp b, Env outer, Env inner){
		if(!b.blscope_) return inner;
		auto next=outer.dup;
		foreach(d,old;outer) if(auto changed=d in inner) if(*changed!=old) next[d]=*changed;
		foreach(d;b.blscope_.mergedVars)
			if(auto value=splitValue(d,inner))
				next[d.mergedInto]=coerceValue(value,typeForDecl(d),typeForDecl(d.mergedInto),inner);
		return next;
	}

	private string statements(Expression[] seq, Env env, Expression resultType, Fallthrough next){
		if(!seq.length) return next(env);
		if(seq.length>=2){
			auto first=unscopedStatement(seq[0]), second=unscopedStatement(seq[1]);
			if(cast(DefineExp)first){
				string afterPair(Env updated){ return statements(seq[2..$],updated,resultType,next); }
				if(auto o=cast(CObserveExp)second){
					if(auto d=observedAssignment(first,o,env,&afterPair)) return d;
				}else if(auto d=observedCall(first,second,env,resultType,&afterPair)) return d;
				if(seq.length>=3) if(auto mapping=cast(DefineExp)second){
					if(auto d=observedMapping(first,mapping,unscopedStatement(seq[2]),env,resultType,
							(Env updated)=>statements(seq[3..$],updated,resultType,next))) return d;
				}
			}
		}
		return statement(seq[0],env,resultType,
			(Env updated) => statements(seq[1..$],updated,resultType,next));
	}

	private string block(CompoundExp b, Env env, Expression resultType, Fallthrough next, size_t start=0){
		if(!b) return next(env);
		return statements(b.s[start..$],enterBlock(b,env),resultType,
			(Env inner) => next(leaveBlock(b,env,inner)));
	}

	// A capitalized query can replay its function's source prefix. Keep that
	// translation in the original function environment.
	private bool[FunctionDef] queryFunctions;
	private bool containsInScope(Expression e, scope bool delegate(Expression) matches){
		if(!e || cast(FunctionDef)e || cast(LambdaExp)e) return false;
		if(matches(e)) return true;
		foreach(c;e.components) if(containsInScope(c,matches)) return true;
		return false;
	}

	private static bool isScopeQuery(Expression e){
		import ast.semantic_ : BuiltIn, isBuiltInCall;
		auto c=cast(CallExp)e;
		if(!c) return false;
		auto k=isBuiltInCall(c);
		return k==BuiltIn.Expectation || k==BuiltIn.Marginal;
	}

	private bool hasScopeQuery(FunctionDef fd){
		if(auto cached=fd in queryFunctions) return *cached;
		return queryFunctions[fd]=containsInScope(fd.body_,(e)=>isScopeQuery(e));
	}

	// Return only variables merged by the PSI scope graph. Branch-local
	// variables disappear in leaveBlock, and unmodified bindings remain in
	// the outer environment captured by the common continuation.
	private string joinedBranches(IteExp i, Env env, Fallthrough next){
		import std.algorithm : canFind, sort;
		if(!i.then || !i.othw || !i.then.blscope_ || !i.othw.blscope_) return null;
		if(definitelyReturns(i.then) || definitelyReturns(i.othw)) return null;
		if(containsInScope(i,(e)=>!!cast(ReturnExp)e)) return null;
		if(queryFrame.function_ && hasScopeQuery(queryFrame.function_)) return null;

		auto merged=receiverRoots(i,env);
		foreach(branch;[i.then,i.othw]) foreach(d;branch.blscope_.mergedVars){
			auto outVar=d.mergedInto;
			if(!outVar || !cast(VarDecl)outVar) return null;
			if(!merged.canFind(outVar)) merged~=outVar;
		}
		merged.sort!((a,b)=>a.getName<b.getName);
		Expression[] types;
		foreach(d;merged){
			auto t=typeForDecl(d);
			if(!t) return null;
			// A specialization handle or a state-dependent type is not a
			// component of a fixed qsym product.
			if(auto ft=cast(ProductTy)t) if(ft.isSquare) return null;
			foreach(id;t.freeIdentifiers) if(merged.canFind(id.meaning)) return null;
			types~=t.eval();
		}
		auto stateType=types.length==1?types[0]:tupleTy(types);
		string stateName;
		try{ stateName=typeName(stateType,env); }
		catch(Exception e){ return null; } // an unneeded binding can remain lexical

		bool representable=true;
		ArraySizes[Declaration] sizes;
		bool firstPath=true;
		string packState(Env after){
			string[] values;
			foreach(d;merged){
				auto v=d in after;
				if(!v || *v in templates || *v in sizedVectors){
					representable=false;
					return point("()");
				}
				if(auto bounds=*v in arraySizes){
					if(firstPath) sizes[d]=*bounds;
					else if(auto prior=d in sizes) prior.include(*bounds);
				}else sizes.remove(d);
				values~=*v;
			}
			firstPath=false;
			return point("("~pack(values)~":"~stateName~")");
		}
		string condition;
		auto outerAnswer=answerType;
		{
			answerType=stateName;
			scope(exit) answerType=outerAnswer;
			condition=bindValue(i.cond,env,(string c)=>
				"(if "~c~" then "~withRankGuard(i.cond,true,env,()=>block(i.then,env,stateType,&packState))~" else "~withRankGuard(i.cond,false,env,()=>block(i.othw,env,stateType,&packState))~")");
		}
		if(!representable) return null;
		return sequence(condition,stateName,outerAnswer,(string state){
			auto after=env.dup;
			foreach(k,d;merged) after[d]=argAt(state,k,merged.length);
			string[] added;
			foreach(d,size;sizes) if(after[d] !in arraySizes){
				arraySizes[after[d]]=size;
				added~=after[d];
			}
			scope(exit) foreach(v;added) arraySizes.remove(v);
			return next(after);
		});
	}

	string functionBody(FunctionDef fd, Env env, size_t start=0,Expression resultAs=null){
		auto savedMethod=updatingMethod;
		if(updatingMethod !is fd) updatingMethod=null;
		scope(exit) updatingMethod=savedMethod;
		auto savedFrame=queryFrame;
		queryFrame=QueryFrame(fd,env);
		scope(exit) queryFrame=savedFrame;
		if(fd.isConstructor) return constructorBody(fd,env,savedMethod);
		if(!structural && !start && !resultAs && !updatingMethod) if(auto law=finiteArrayLaw(fd)) return law;
		auto savedDraws=thresholdDraws;
		if(!structural) thresholdDraws=sampledThresholds(fd);
		scope(exit) thresholdDraws=savedDraws;
		auto resultType=updatingMethod?methodResultType(fd):resultAs?resultAs:fd.ret;
		return block(fd.body_,env,resultType,(Env after){
			if(fd.ret==unit) return point(updatingMethod?pack([pack(null),after[fd.context]]):pack(null));
			// Type checking proves this continuation unreachable (e.g. while true).
			enforce(definitelyReturns(fd.body_),"non-unit PSI function falls through: "~fd.getName);
			return reject(typeName(resultType,env));
		},start);
	}

	string blockValue(CompoundExp b, Env env){
		if(!b.s.length) return point(pack(null));
		auto last=b.s[$-1];
		auto oldAnswer=answerType;
		answerType=typeName(last.type,env);
		scope(exit) answerType=oldAnswer;
		return statements(b.s[0..$-1],enterBlock(b,env),last.type,
			(Env inner)=>expression(last,inner));
	}

	private Declaration destination(Identifier id, AAssignExp.Replacement[] changes){
		auto d=id.meaning;
		foreach(r;changes) if(r.previous is d||d.isSplitFrom(r.previous)) return r.new_;
		return d;
	}

	// An indexed lvalue carries the value read and a write-back continuation.
	// In a compound assignment both use the same evaluated array and subscript.
	private alias WriteBack = string delegate(string);
	private alias UseAddress = string delegate(string,Expression,Expression,WriteBack);

	private string withAddress(Expression lhs, AAssignExp.Replacement[] changes, Env env,
		Fallthrough next, UseAddress use){
		if(auto a=cast(TypeAnnotationExp)lhs) return withAddress(a.e,changes,env,next,use);
		if(auto id=cast(Identifier)lhs){
			auto dest=destination(id,changes);
			string apply(string container,Expression from){
				auto valueType=typeForDecl(dest);
				auto array=container in sizedVectors;
				auto storage=array?vectorStorage(valueType):valueType;
				if(array){ container=*array; from=vectorStorage(from); }
				return use(container,from,storage,(string value){
					auto updated=env.dup;
					// A persistent update can mention its predecessor in several fields.
					// Share the new container across all subsequent reads and updates.
					auto name=fresh();
					auto binding=array && cast(VectorTy)valueType?rememberVector(name):name;
					updated[dest]=binding;
					// An update to an element preserves its container's size.
					if(auto n=container in arraySizes) arraySizes[binding]=*n;
					scope(exit) arraySizes.remove(binding);
					if(updatingMethod && isReceiver(id,updatingMethod.context)) updated[updatingMethod.context]=binding;
					return "(λ("~name~":"~typeName(storage,env)~")."~next(updated)~")("~value~")";
				});
			}
			// Repeated targets in a simultaneous pattern share one SSA destination.
			// Each component update must preserve writes to earlier components.
			if(auto latest=dest in env) return apply(*latest,typeForDecl(dest));
			auto bound=splitValue(id.meaning,env);
			if(bound in sizedVectors) return apply(bound,lhs.type);
			return bindValue(lhs,env,(string container)=>apply(container,lhs.type));
		}
		if(auto field=cast(FieldExp)lhs){
			auto ty=recordOf(field.e.type);
			enforce(!!ty,"qsym field update requires a dat value");
			auto slot=fieldNumber(field);
			return withAddress(field.e,changes,env,next,(string record,Expression from,Expression to,WriteBack store){
				auto fields=recordFields(ty);
				auto fieldEnv=recordEnv(to,env);
				return use(projectRecord(ty,record,slot,fieldEnv),field.type,field.type,(string value){
					string[] values;
					foreach(i,d;fields) values~=i==slot?value:projectRecord(ty,record,i,fieldEnv);
					foreach(i,_;recordCaptures(ty)) values~=text("get(",record,",",fields.length+i,")");
					return store(constructRecord(ty,values,fieldEnv));
				});
			});
		}
		auto idx=cast(IndexExp)lhs;
		enforce(!!idx,"unsupported qsym update address: "~lhs.toString());
		return withAddress(idx.e,changes,env,next,(string container,Expression from,Expression to,WriteBack store){
			return bindValue(idx.a,env,(string subscript){
				if(auto array=cast(ArrayTy)to){
					auto widened=coerceValue(container,from,to,env);
					return checkedArrayIndex(widened,subscript,idx.a.type,env,answerType,(string index)=>
						use(arrayEntry(container,index),idx.type,array.next,(string v)=>
							store(arrayReplace(widened,index,v,typeName(array.next,env)))));
				}
				auto oldFields=tupleFields(from,env), newFields=tupleFields(to,env);
				enforce(oldFields && newFields && oldFields.length==newFields.length,
					"unsupported qsym indexed update of "~from.toString());
				import std.conv : text, toIndex=to;
				auto literal=idx.a.asIntegerConstant(true);
				if(literal && (literal.get()<0 || literal.get()>=oldFields.length)) return boundsFailure(answerType);
				auto vector=cast(VectorTy)to;
				enforce(literal||vector,"dynamic qsym update of a heterogeneous tuple");
				auto target=literal?newFields[literal.get().toIndex!size_t]:vector.next;
				auto natural=isSubtype(idx.a.type,ℕt());
				auto index=literal?text(literal.get()):natural?coerceValue(subscript,idx.a.type,ℕt(),env):"floorN("~subscript~")";
				auto at=literal?oldFields[literal.get().toIndex!size_t]:idx.type;
				auto result=use("get("~container~","~index~")",at,target,(string value){
					string[] items;
					foreach(j;0..newFields.length){
						auto keep=coerceValue(text("get(",container,",",j,")"),oldFields[j],newFields[j],env);
						if(literal) items~=literal.get()==j?value:keep;
						else items~=text("(if ",index,"=",j," then ",value," else ",keep,")");
					}
					return store("("~tupleValue(items)~":"~typeName(to,env)~")");
				});
				if(literal) return result;
				auto ok=text(index,"<",oldFields.length);
				if(!natural) ok="0≤"~subscript~"∧inZ("~subscript~")∧"~ok;
				return guardBounds(ok,result,answerType);
			});
		});
	}

	private string bindPattern(Expression lhs, string value, Expression type, AAssignExp.Replacement[] changes,
		Env env, Fallthrough next, TupleExp source=null){
		import std.conv : text;
		if(auto ann=cast(TypeAnnotationExp)lhs)
			return bindPattern(ann.e,coerceValue(value,type,ann.type,env),ann.type,changes,env,next);
		if(auto cat=cast(CatExp)lhs){
			auto a=cast(ArrayTy)type;
			auto v=cast(VectorTy)type;
			if(auto fields=type.isTupleTy){
				auto left=cat.e1.type.isTupleTy, right=cat.e2.type.isTupleTy;
				enforce(left || right,"PSI tuple split requires the length of one side");
				if((left && left.length>fields.length) || (right && right.length>fields.length) ||
						(left && right && left.length!=fields.length-right.length)) return boundsFailure(answerType);
				auto mid=left?left.length:fields.length-right.length;
				string piece(Expression part,size_t lo,size_t hi){
					auto source=fields[lo..hi];
					string[] items;
					foreach(i;lo..hi) items~=text("get(",value,",",i,")");
					auto row="("~tupleValue(items)~":"~typeName(source,env)~")";
					return coerceValue(row,source,part.type,env);
				}
				return bindPattern(cat.e1,piece(cat.e1,0,mid),cat.e1.type,changes,env,(Env inner)=>
					bindPattern(cat.e2,piece(cat.e2,mid,fields.length),cat.e2.type,changes,inner,next));
			}
			enforce(a||v,"PSI split requires a sequence");
			auto elem=a?a.next:v.next;
			auto elementType=typeName(elem,env);
			auto arr=a?value:arrayCoercion(value,type,arrayTy(elem),env);
			auto n=arrayLength(arr);
			string arity(Expression part){
				if(auto fields=part.type.isTupleTy) return text(fields.length);
				if(auto vt=cast(VectorTy)part.type) return dimension(vt.num,env);
				return null;
			}
			auto nl=arity(cat.e1), nr=arity(cat.e2);
			enforce(nl||nr,"qsym array split requires the length of one side");
			auto mid=nl?nl:"("~n~" sub "~nr~")";
			string piece(Expression part,string start,string end){
				if(auto sub=cast(ArrayTy)part.type)
					return arraySlice(arr,start,end,elementType);
				auto fields=part.type.isTupleTy;
				enforce(fields !is null,"nonconstant fixed vector length in qsym array split");
				string[] values;
				foreach(j;0..fields.length) values~=coerceValue(arrayEntry(arr,text("(",start,"+",j,")")),elem,fields[j],env);
				return "("~tupleValue(values)~":"~typeName(part.type,env)~")";
			}
			auto fits=nl&&nr?"("~nl~"+"~nr~")="~n:(nl?nl:nr)~"≤"~n;
			auto result=bindPattern(cat.e1,piece(cat.e1,"0",mid),cat.e1.type,changes,env,(Env inner)=>
				bindPattern(cat.e2,piece(cat.e2,mid,n),cat.e2.type,changes,inner,next));
			return guardBounds(fits,result,answerType);
		}
		auto tuple=cast(TupleExp)lhs;
		auto vector=cast(VectorExp)lhs;
		if(tuple||vector){
			auto pieces=tuple?tuple.e:vector.e;
			auto a=cast(ArrayTy)type, v=cast(VectorTy)type;
			auto fields=type.isTupleTy;
			enforce(a||v||fields,"qsym cannot unpack "~type.toString());
			string project(size_t i,Env inner){
				if(i==pieces.length) return next(inner);
				auto ty=a?a.next:v?v.next:fields[i];
				auto x=a?arrayEntry(value,text(i)):text("get(",value,",",i,")");
				// Preserve literal inputs for a closed loop transition. The
				// tuple itself has already evaluated all fields exactly once.
				if(source && isNumericTy(ty) && source.e.length==pieces.length && cast(LiteralExp)source.e[i] &&
						isEqual(source.e[i].type,ty,null))
					if(auto literal=trivial(source.e[i],env)) x=literal;
				return bindPattern(pieces[i],x,ty,changes,inner,(Env after)=>project(i+1,after));
			}
			auto result=project(0,env);
			if(fields) return result;
			auto n=a?arrayLength(value):dimension(v.num,env);
			return guardBounds(text(n,"=",pieces.length),result,answerType);
		}
		if(cast(WildcardExp)lhs) return next(env);
		if(auto field=cast(FieldExp)lhs) if(activeConstructor && isReceiver(field.e,activeConstructor.thisVar)){
			auto member=cast(VarDecl)field.f.meaning;
			enforce(!!member,"expected a field in a PSI constructor pattern");
			auto updated=env.dup;
			updated[member]=coerceValue(value,type,member.vtype,env);
			return next(updated);
		}
		if(cast(FieldExp)lhs || cast(IndexExp)lhs)
			return withAddress(lhs,changes,env,next,(string _,Expression from,Expression to,WriteBack store)=>
				store(coerceValue(value,type,to,env)));
		auto id=cast(Identifier)lhs;
		enforce(!!id,"unsupported qsym assignment target: "~lhs.toString());
		auto updated=env.dup;
		updated[destination(id,changes)]=value;
		return next(updated);
	}

	// A widening annotation such as 0:ℚ is translated via a strict
	// binding. Retain its literal value for finite state enumeration.
	private string[string] loopLiterals;

	private string assignment(Expression lhs, Expression rhs, AAssignExp.Replacement[] changes,
		Env env, Fallthrough next){
		string assign(string v,Env updated){
			if(cast(IndexExp)lhs || cast(FieldExp)lhs) return withAddress(lhs,changes,updated,next,
				(string _,Expression from,Expression to,WriteBack store)=>store(coerceValue(v,rhs.type,to,env)));
			string literal;
			if(auto a=cast(TypeAnnotationExp)observationOperand(rhs)) if(cast(LiteralExp)a.e){
				auto from=isNumericTy(a.e.type), to=isNumericTy(a.type);
				if(from && from<=to && to<=NumericType.ℝ) if(auto value=trivial(a.e,env))
					literal=coerceValue(value,a.e.type,a.type,env);
			}
			ArraySizes length;
			bool remember=cast(ArrayTy)rhs.type && v !in arraySizes && !hasReceiverCall(rhs) &&
				arraySizeRange(rhs,env,length);
			if(remember) arraySizes[v]=length;
			scope(exit) if(remember) arraySizes.remove(v);
			if(literal) loopLiterals[v]=literal;
			scope(exit) if(literal) loopLiterals.remove(v);
			return bindPattern(lhs,v,rhs.type,changes,updated,
				(Env after)=>afterObservedAssignment(lhs,rhs,changes,env,after,next),cast(TupleExp)rhs);
		}
		if(cast(Identifier)lhs) if(auto vector=storeSizedVector(rhs,env,&assign)) return vector;
		if(auto generic=selectGeneric(rhs,env,&assign)) return generic;
		return stateValue(rhs,env,&assign);
	}

	// Only the isolated translator for a finite loop installs this handler.
	// A prelude function entered while computing a visit still returns to
	// its caller through the ordinary function translation.
	private string delegate(ReturnExp,Env) visitReturn;

	private string statement(Expression e, Env env, Expression resultType, Fallthrough next){
		import astopt : trace;
		import std.stdio : writeln;
		if(trace) writeln("statement: ",e);
		if(queryFrame.reachingQuery) if(auto r=cast(ReturnExp)e) return returnBeforeQuery(r,resultType,env);
		auto savedStateAnswer=stateAnswer;
		stateAnswer=resultType;
		scope(exit) stateAnswer=savedStateAnswer;
		if(auto b=cast(CompoundExp)e) return block(b,env,resultType,next);
		if(auto d=cast(DefineExp)e) return assignment(d.e1,d.e2,d.replacements,env,next);
		if(auto a=cast(AssignExp)e) return assignment(a.e1,a.e2,a.replacements,env,next);
		if(auto a=isOpAssignExp(e)){
			// Use the resolved binary operation, including all semantic coercions.
			import ast.parser : binaryOps;
			import std.algorithm : endsWith;
			static foreach(op;binaryOps){
				static if(op.endsWith("←")&&op!="←"){
					if(auto update=cast(BinaryExp!(Tok!op))a){
						if(cast(IndexExp)a.e1 || cast(FieldExp)a.e1){
							auto b=cast(ABinaryExp)update.operation;
							return withAddress(a.e1,a.replacements,env,next,(string old,Expression from,Expression to,WriteBack store){
								if(cast(AndThenExp)b || cast(OrElseExp)b){
									auto rhs=bindValue(b.e2,env,(string v)=>store(coerceValue(v,b.e2.type,to,env)));
									auto skip=store(coerceValue(old,from,to,env));
									return cast(AndThenExp)b?"(if "~old~" then "~rhs~" else "~skip~")"
										:"(if "~old~" then "~skip~" else "~rhs~")";
								}
								return bindValue(b.e2,env,(string rhs)=>sequence(binaryExpr(b,old,rhs,env),typeName(b.type,env),answerType,
									(string v)=>store(coerceValue(v,b.type,to,env))));
							});
						}
						return assignment(a.e1,update.operation,a.replacements,env,next);
					}
				}
			}
		}
		if(auto r=cast(ReturnExp)e){
			if(visitReturn && !queryFrame.function_) return visitReturn(r,env);
			if(!updatingMethod && (!r.e || !hasReceiverCall(r.e))) return r.e?exprAs(r.e,resultType,env):point(pack(null));
			auto wanted=updatingMethod?updatingMethod.ret:resultType;
			string finish(string value,Env after){
				auto v=r.e?coerceValue(value,r.e.type,wanted,after):value;
				return point(updatingMethod?pack([v,after[updatingMethod.context]]):v);
			}
			return r.e?stateValue(r.e,env,&finish):finish(pack(null),env);
		}
		if(auto c=cast(CommaExp)e) return statements([c.e1,c.e2],env,resultType,next);
		if(auto i=cast(IteExp)e){
			if(isTrue(i.cond)) return block(i.then,env,resultType,next);
			if(isFalse(i.cond)) return block(i.othw,env,resultType,next);
			if(hasReceiverCall(i.cond)) return stateValue(i.cond,env,(string c,Env after)=>
				"(if "~c~" then "~withRankGuard(i.cond,true,after,()=>block(i.then,after,resultType,next))~" else "~withRankGuard(i.cond,false,after,()=>block(i.othw,after,resultType,next))~")");
			if(auto joined=joinedBranches(i,env,next)) return joined;
			return bindValue(i.cond,env,(string c)=>
				"(if "~c~" then "~withRankGuard(i.cond,true,env,()=>block(i.then,env,resultType,next))~" else "~withRankGuard(i.cond,false,env,()=>block(i.othw,env,resultType,next))~")");
		}
		if(auto iteration=iterationStatement(e,env,resultType,next)) return iteration;
		if(auto o=cast(ObserveExp)e){
			// The checker omits outgoing values on an impossible path.
			if(isFalse(o.e)) return reject(typeName(resultType,env));
			return stateValue(o.e,env,(string c,Env after)=>
				"(if "~c~" then "~withRankGuard(o.e,true,after,()=>afterObservedTest(o.e,after,next))~" else "~reject(typeName(resultType,env))~")");
		}
		if(auto a=cast(AssertExp)e){
			import astopt : noCheck;
			if(noCheck||isTrue(a.e)) return next(env);
			if(isFalse(a.e)) return fault(typeName(resultType,env));
			return stateValue(a.e,env,(string c,Env after)=>"(if "~c~" then "~withRankGuard(a.e,true,after,()=>afterObservedTest(a.e,after,next))~" else "~fault(typeName(resultType,env))~")");
		}
		if(auto o=cast(CObserveExp)e){
			if(auto d=directObservation(o,env,next)) return d;
			throw new Exception(text("cobserve needs a fresh continuous coordinate in its incoming joint at ",o.loc));
		}
		if(auto f=cast(ForgetExp)e){
			enforce(!f.val,"qsym translation of checked forget is unsupported");
			return next(env);
		}
		if(auto d=cast(DatDecl)e){
			auto captured=env.dup;
			if(d.constructor) captured[d.constructor]=captureConstructor(d,env);
			return next(captured);
		}
		if(auto f=cast(FunctionDef)e){
			auto captured=env.dup;
			auto generic=captureGeneric(f,env);
			captured[f]=generic?generic:functionValue(f,env);
			return next(captured);
		}
		return stateValue(e,env,(string unused,Env after)=>next(after));
	}

	// Literal zero and one have no back edge. Preserve the ordinary block
	// entry and exit scopes while avoiding an artificial query visit index.
	private int smallRepeat(RepeatExp r){
		if(!cast(LiteralExp)r.num) return -1;
		auto n=r.num.asIntegerConstant();
		if(!n) return -1;
		return n.get()<=0?0:n.get()==1?1:-1;
	}

	// Count visits only when the source bounds determine a small integer
	// progression. Other ranges and a zero step keep the usual test.
	private int shortLoopCount(Expression loop,Env env,int limit=10){
		import util : ℤ, floordiv, floormod;
		if(auto r=cast(RepeatExp)loop){
			size_t n;
			return staticNatural(r.num,env,n) && n<=limit ? cast(int)n : -1;
		}
		auto f=cast(ForExp)loop;
		if(!f) return -1;
		auto range=f.aggr.isRange;
		bool known(Expression e,out ℤ value){
			size_t n;
			auto field=cast(FieldExp)e;
			if(staticNatural(e,env,n) || (field && !field.f.meaning && field.f.name=="length" &&
					cast(Identifier)field.e && staticArraySize(field.e,env,n))){
				value=ℤ(n);
				return true;
			}
			if(auto sub=cast(SubExp)e){
				size_t l,r;
				if(!staticNatural(sub.e1,env,l) || !staticNatural(sub.e2,env,r)) return false;
				value=ℤ(l)-ℤ(r);
				return true;
			}
			if(auto neg=cast(UMinusExp)e) if(staticNatural(neg.e,env,n)){
				value=-ℤ(n);
				return true;
			}
			return false;
		}
		ℤ l,u,step=ℤ(1);
		if(!known(range.left,l) || !known(range.right,u)) return -1;
		if(range.step && (!known(range.step,step) || step==0)) return -1;
		// Align the first index with the same anchor as forLoop. For a
		// descending range the floor remainder has the sign of the step.
		auto anchor=range.leftExclusive==range.rightExclusive?floordiv(l+u,ℤ(2)):range.leftExclusive?u:l;
		auto adjust=floormod(anchor-l,step);
		if(range.leftExclusive && adjust==0) adjust=step;
		auto index=l+adjust;
		foreach(int i;0..limit+1){
			if((step>0?index>u:index<u) || (range.rightExclusive && index==u)) return i;
			index+=step;
		}
		return -1;
	}

	// A literal subscript can discharge a bounds check and select the latest
	// write without carrying a whole array lookup through a higher-order
	// step. Only duplicate tiny bodies with a single small draw, or a
	// deterministic nested scan involving at most four visits in total.
	private bool literalArrayLoop(ForExp loop,Env env,int trips,out size_t first){
		import ast.semantic_ : isPreludeCall;
		if(!loop || trips<1 || trips>3 || hasReceiverCall(loop.bdy)) return false;
		auto range=loop.aggr.isRange;
		if(!range || range.step || range.leftExclusive ||
				!staticNatural(range.left,env,first) || first>size_t.max-3) return false;
		bool arrayOperation,draw,nested;
		bool skip=containsInScope(loop.bdy,(Expression e){
			if(cast(WhileExp)e || cast(RepeatExp)e) return true;
			if(auto a=cast(IndexExp)e) if(cast(ArrayTy)a.e.type) arrayOperation=true;
			if(cast(CatAssignExp)e) arrayOperation=true;
			if(auto inner=cast(ForExp)e){
				if(nested || draw || !inner.aggr.isRange) return true;
				auto count=shortLoopCount(inner,env);
				if(count<1 || count*trips>4) return true;
				nested=true;
			}
			if(auto call=cast(CallExp)e){
				if(draw || nested || !isPreludeCall(call)) return true;
				IntegerBound support;
				if(!integerSupport(call,env,support) || support.last-support.first>2) return true;
				draw=true;
			}
			return false;
		});
		return arrayOperation && !skip;
	}

	// Nested loops and multiple independent draws per iteration can still
	// expand exponentially when the simplifier evaluates the shared step.
	private bool smallLoopBody(CompoundExp body,int visits){
		import ast.semantic_ : isPreludeCall;
		size_t calls;
		return !containsInScope(body,(Expression e){
			if(cast(WhileExp)e || cast(RepeatExp)e || cast(ForExp)e) return true;
			if(auto call=cast(CallExp)e) if(!receiverMethod(call)){
				// Allow ten tosses of one coin. Be more conservative for a
				// wider draw or several potential draws in each iteration.
				if(visits>5 && isPreludeCall(call)!="flip") return true;
				if(++calls>1 && calls*visits>6) return true;
			}
			return false;
		});
	}

	private string iterationStatement(Expression e,Env env,Expression resultType,Fallthrough next,QueryVisit target=QueryVisit.init){
		if(auto w=cast(WhileExp)e)
			return loop(w.bdy,env,resultType,next,null,null,null,null,
				(Env current,string _,Fallthrough yes,Fallthrough no)=>stateValue(w.cond,current,
					(string c,Env after)=>"(if "~c~" then "~yes(after)~" else "~no(after)~")"),w.cond,w,target);
		if(auto r=cast(RepeatExp)e){
			auto count=smallRepeat(r);
			if(count==0) return next(loopExit(r.bdy,env,enterBlock(r.bdy,env)));
			if(count==1) return block(r.bdy,env,resultType,next);
			return stateValue(r.num,env,(string n,Env after)=>loop(r.bdy,after,resultType,next,
				"floorN(max(0,"~coerceValue(n,r.num.type,ℤt(),env)~"))","ℕ",
				(string i)=>"("~i~" sub 1)",null,
				(Env current,string i,Fallthrough yes,Fallthrough no)=>"(if "~i~"=0 then "~no(current)~" else "~yes(current)~")",null,r,target,"floorN(max(0,"~coerceValue(n,r.num.type,ℤt(),env)~"))+1"));
		}
		if(auto f=cast(ForExp)e) return forLoop(f,env,resultType,next,target);
		return null;
	}

	// Loop exits name merged SSA variables even when the body runs zero times.
	private Env loopExit(CompoundExp body,Env outer,Env live){
		auto done=outer.dup;
		foreach(d;body.blscope_.splitVars){
			foreach(outgoing;body.blscope_.mergedVars)
				if(outgoing.getId==d.getId)
					if(auto v=splitValue(d,live)) done[outgoing.mergedInto]=coerceValue(v,typeForDecl(d),typeForDecl(outgoing.mergedInto),live);
		}
		return done;
	}

	private struct Carried{
		Declaration source, entry, exit, merged;
		bool arrayStorage;
		Expression argumentType; // before widening at a tail-call entry
	}

	// A direct tail call is a loop back edge carrying the next arguments.
	// Only already evaluated scalar arguments can seed the first row. Other
	// applications retain the original call-by-value function translation.
	private string finiteTailCall(CallExp call,Env env){
		if(sourceStage || insideLoopStep || visitReturn || call.isSquare) return null;
		auto id=cast(Identifier)call.e;
		if(!id || !id.meaning) return null;
		auto fd=cast(FunctionDef)id.meaning.canonicalSource;
		if(!fd || fd in env || !fd.body_ || !fd.ret || fd.isSquare || fd.context || fd.capturedDecls.length ||
				!fd.params.length || fd.params.length>6 || (fd.isTuple && fd.params.length==1)) return null;
		auto result=isNumericTy(fd.ret);
		if(!result || result>NumericType.ℝ) return null;
		Expression[] args=[call.arg];
		if(fd.isTuple){
			auto tuple=cast(TupleExp)observationOperand(call.arg);
			if(!tuple || tuple.e.length!=fd.params.length) return null;
			args=tuple.e;
		}
		Env initial;
		Carried[] carried;
		foreach(i,p;fd.params){
			auto arg=observationOperand(args[i]);
			if(!arg || !arg.type || !p.vtype) return null;
			auto f=isNumericTy(arg.type), t=isNumericTy(p.vtype);
			if(!f || f>t || t>NumericType.ℝ) return null;
			string input;
			if(cast(LiteralExp)arg) input=trivial(arg,env);
			else if(auto name=cast(Identifier)arg) input=splitValue(name.meaning,env);
			if(!input) return null;
			initial[p]=input;
			carried~=Carried(p,p,p,p,false,arg.type);
		}
		auto saved=serial;
		scope(exit) serial=saved;
		return finiteLoopLaw(fd.body_,null,fd.ret,initial,carried,fresh(),null,0,fd);
	}

	// Compile one visit, with the back edge and normal exit replaced by
	// distinct concrete outcomes. Keep the actual exit continuation shared.
	private string finiteLoopLaw(CompoundExp body,Expression condition,Expression resultType,
			Env outer,Carried[] carried,string state,Fallthrough finish,size_t count=0,FunctionDef tail=null){
		import std.algorithm : any;
		import astopt : trace,deferIntegration;
		import ast.semantic_ : isPreludeCall;
		import qsymfiniteloops : finiteWhile,finiteRepeat,ExitLaw;
		import qsymoutcomes : NeedOutcomes;
		if(trace || deferIntegration || carried.length>6) return null;
		// A small finite draw read but never assigned in the body
		// stays fixed throughout the loop. Include it in each row.
		void capture(Identifier id){
			auto d=id.meaning;
			while(d && d !in outer) d=d.splitFrom;
			if(!d || (outer[d] !in drawBounds && outer[d] !in thresholdValues) || carried.any!(c=>c.source is d)) return;
			carried~=Carried(d,d,d,d);
		}
		size_t budget=128, paths=1;
		bool mayReturn,hasBackEdge,threshold;
		CallExp backEdge(Expression value){
			if(!tail) return null;
			auto call=cast(CallExp)observationOperand(value);
			if(!call || call.isSquare) return null;
			auto id=cast(Identifier)call.e;
			return id && id.meaning && id.meaning.canonicalSource is tail ? call : null;
		}
		// In an expression-bodied function each arm of a returned
		// conditional is itself in tail position, but its guard is not.
		IteExp tailConditional(Expression value){
			if(!tail) return null;
			auto ite=cast(IteExp)observationOperand(value);
			return ite && ite.then && ite.othw && ite.then.s.length==1 && ite.othw.s.length==1 ? ite : null;
		}
		bool supported(Expression e,bool returned=false){
			if(!e || !budget || cast(WhileExp)e || cast(ForExp)e || cast(RepeatExp)e ||
					cast(FunctionDef)e || cast(LambdaExp)e || cast(CObserveExp)e || cast(PlaceholderExp)e)
				return false;
			--budget;
			if(auto id=cast(Identifier)e){
				if(tail && id.meaning && id.meaning.canonicalSource is tail) return false;
				capture(id);
			}
			if(auto ret=cast(ReturnExp)e){
				if(!ret.e) return false;
				mayReturn=true;
				return supported(ret.e,true);
			}
			if(returned){
				if(auto call=backEdge(e)){
					hasBackEdge=true;
					return supported(call.arg);
				}
				if(auto i=tailConditional(e))
					return supported(i.cond) && supported(i.then.s[0],true) && supported(i.othw.s[0],true);
			}
			if(auto call=cast(CallExp)e){
				auto name=isPreludeCall(call);
				if(auto law=call in thresholdDraws){ threshold=true; paths*=law.points.length; }
				else if(name=="flip" || name=="bernoulli") paths*=2;
				else if(name=="uniformInt" || name=="categorical" || name=="binomial"){
					IntegerBound support;
					if(!integerSupport(call,outer,support) || support.last<support.first ||
							support.last-support.first>=maxFiniteAtoms) return false;
					paths*=1+(support.last-support.first).toLong();
				}else return false;
				if(paths>maxFiniteAtoms) return false;
			}
			foreach(child;e.components) if(!supported(child)) return false;
			return true;
		}
		if(condition && (!supported(condition) || mayReturn)) return null;
		if(!supported(body) || carried.length>6 || (tail && !hasBackEdge)) return null;
		if(paths==1 && !threshold && !carried.any!(c=>splitValue(c.source,outer) in thresholdValues)) return null;

		// The visit number is not a PSI variable in a repeat. Excluding
		// it allows the same row to be reused at different visit numbers.
		Expression[] rowTypes=[Bool()];
		string[] types;
		auto inputs=outer.dup;
		foreach(k,c;carried){
			auto ty=typeForDecl(c.entry);
			auto numeric=isNumericTy(ty);
			if(!numeric || numeric>NumericType.ℝ) return null;
			rowTypes~=ty;
			types~=typeName(ty,outer);
			inputs[c.source]=argAt(state,k,carried.length);
		}
		auto stateType=packType(types);
		auto current=enterBlock(body,inputs);
		string returnType;
		if(mayReturn){
			auto numeric=isNumericTy(resultType);
			if(!numeric || numeric>NumericType.ℝ || updatingMethod || queryFrame.reachingQuery) return null;
			returnType=typeName(resultType,current);
			rowTypes~=Bool();
			rowTypes~=resultType;
		}

		// A sampled entry value is already bound. Enumerate its support
		// only to select the correct row, never to draw it a second time.
		string[] seeds, guards;
		enum seedLimit=16;
		bool entries(size_t k,string[] values,string guard){
			if(k==carried.length){
				if(seeds.length==seedLimit) return false;
				seeds~=pack(values);
				guards~=guard;
				return true;
			}
			auto c=carried[k];
			auto input=splitValue(c.source,outer);
			auto from=c.argumentType?c.argumentType:typeForDecl(c.source);
			string[] options;
			if(auto literal=input in loopLiterals)
				return entries(k+1,values~coerceValue(*literal,from,typeForDecl(c.entry),outer),guard);
			if(from is Bool() && input!="true" && input!="false")
				options=["false","true"];
			else if(auto cells=input in thresholdValues) options=*cells;
			else if(auto bound=input in drawBounds){
				if(bound.last-bound.first>=seedLimit) return false;
				for(auto i=bound.first;i<=bound.last;++i) options~=text("(",i,":",typeName(from,outer),")");
			}
			auto initial=coerceValue(input,from,typeForDecl(c.entry),outer);
			if(!options.length) return entries(k+1,values~initial,guard);
			foreach(option;options){
				auto value=coerceValue(option,from,typeForDecl(c.entry),outer);
				auto test="("~initial~"="~value~")";
				if(!entries(k+1,values~value,guard?guard~"∧"~test:test)) return false;
			}
			return true;
		}
		if(!entries(0,null,null)) return null;

		// Speculative translation cannot introduce assumptions or binders
		// into the enclosing program if the reachable graph is not finite.
		ExitLaw[] laws;
		try{
			auto step=new typeof(this);
			step.tagged=tagged;
			step.serial=serial;
			step.thresholdDraws=thresholdDraws;
			auto row=tupleTy(rowTypes);
			step.stateAnswer=row;
			auto rowType=typeName(row,current);
			step.answerType=rowType;
			string emit(Env live,bool again,string result=null){
				string[] items=[again?"true":"false"];
				foreach(c;carried){
					auto from=again?c.exit:c.entry;
					auto value=splitValue(from,live);
					if(!value) throw new Exception("open loop state");
					items~=step.coerceValue(value,typeForDecl(from),typeForDecl(c.entry),live);
				}
				if(mayReturn){
					items~=result?"true":"false";
					items~=result?result:returnType=="𝔹"?"false":"(0:"~returnType~")";
				}
				return step.point("("~tupleValue(items)~":"~rowType~")");
			}
			// Early returns emit only their result. The input state fills
			// the unused state slots so all branches share one product type.
			string returned(Expression value,Env live){
				if(auto i=tailConditional(value))
					return step.bindValue(i.cond,live,(string test)=>"(if "~test~" then "~
						returned(i.then.s[0],live)~" else "~returned(i.othw.s[0],live)~")");
				if(auto call=backEdge(value))
					return step.bindAs(call.arg,tail.ftype.dom,live,(string args){
						Env updated;
						foreach(i,p;tail.params) updated[p]=argAt(args,i,tail.params.length);
						return emit(updated,true);
					});
				return step.bindAs(value,resultType,live,(string result)=>emit(current,false,result));
			}
			if(mayReturn) step.visitReturn=(ReturnExp ret,Env live)=>returned(ret.e,live);
			string advance(Env live){
				return step.statements(body.s,live,row,(Env updated)=>tail?step.reject(rowType):emit(updated,true));
			}
			auto visit=condition ? step.stateValue(condition,current,(string test,Env after)=>
				"(if "~test~" then "~advance(after)~" else "~emit(after,false)~")") : advance(current);
			auto kernel="(λ("~state~":"~stateType~")."~visit~")";
			if(condition || tail){
				if(!finiteWhile(kernel,seeds,types,returnType,tagged,laws)) return null;
			}else if(!finiteRepeat([kernel],seeds,types,returnType,tagged,count,laws)) return null;
		}catch(NeedOutcomes e){ throw e; }
		catch(Exception e){ return null; }

		string selectRow(string[] terms){
			auto row=terms[$-1];
			foreach_reverse(i;0..terms.length-1)
				if(terms[i]!=row) row="(if "~guards[i]~" then "~terms[i]~" else "~row~")";
			return row;
		}
		auto continuation=tail?null:finish(current);
		string[] rows, terminal;
		bool hasExits,hasTerminal;
		foreach(law;laws){
			string[] exits, answers;
			foreach(exit;law.exits){
				auto value=types.length==1 ? exit.value : "("~exit.value~":"~stateType~")";
				exits~="scaleD("~exit.weight.toString~",δ("~value~"))";
			}
			foreach(answer;law.returns)
				answers~="scaleD("~answer.weight.toString~","~point(answer.value)~")";
			if(!law.failure.zero)
				answers~="scaleD("~law.failure.toString~","~fault(answerType)~")";
			hasExits|=exits.length>0;
			hasTerminal|=answers.length>0;
			rows~=exits.length?addAtoms(exits):"zeroD("~stateType~")";
			terminal~=answers.length?addAtoms(answers):reject(answerType);
		}
		if(!hasExits) return selectRow(terminal);
		auto ok="bindD("~selectRow(rows)~",λ("~state~":"~stateType~")."~continuation~")";
		return hasTerminal?"addD("~ok~","~selectRow(terminal)~")":ok;
	}

	// A back edge of a residual loop must remain a direct kernel call.
	// Passing it inside a continuation to a composed step would make the
	// syntactic admissibility check treat it as a possible inspection.
	private bool insideLoopStep;

	// The semantic scope graph identifies the variables that flow around the
	// back edge. Values captured from the enclosing scope need no state slot.
	private string loop(CompoundExp body, Env outer, Expression resultType, Fallthrough next,
		string start, string indexType, string delegate(string) increment, Declaration indexVar,
		LoopTest test, Expression condition, Expression sourceLoop, QueryVisit target, string fuel=null){
		Carried[] carried;
		foreach(d;body.blscope_.splitVars){
			auto value=splitValue(d.splitFrom,outer);
			if(!value) continue;
			foreach(outgoing;body.blscope_.mergedVars){
				if(outgoing.getId!=d.getId||outgoing.isDerivedFrom(d)) continue;
				carried~=Carried(d.splitFrom,d,outgoing,outgoing.mergedInto);
				break;
			}
		}
		import std.algorithm : any;
		foreach(d;receiverRoots(body,outer)~receiverRoots(condition,outer)){
			if(carried.any!(c=>c.source is d)) continue;
			carried~=Carried(d,d,d,d);
		}
		auto rec=fresh(), state=fresh();
		string[] componentTypes, initial;
		if(start){
			componentTypes~=indexType;
			initial~=start;
		}
		bool carriesVector;
		foreach(ref c;carried){
			auto value=splitValue(c.source,outer);
			c.arrayStorage=(value in sizedVectors) !is null;
			carriesVector|=c.arrayStorage;
			auto type=typeForDecl(c.entry);
			if(c.arrayStorage) type=vectorStorage(type);
			componentTypes~=typeName(type,outer);
			initial~=coerceValue(value,typeForDecl(c.source),type,outer);
		}
		auto conditionQuery=containsInScope(condition,(e)=>isScopeQuery(e));
		auto countVisits=conditionQuery || containsInScope(body,(e)=>isScopeQuery(e));
		if(countVisits){
			componentTypes~="ℕ";
			initial~="(0:ℕ)";
		}
		auto ordinal=countVisits?argAt(state,initial.length-1,initial.length):null;
		auto stateType=packType(componentTypes);
		auto ix=start?argAt(state,0,initial.length):null;
		auto before=outer.dup;
		foreach(k,c;carried){
			auto slot=argAt(state,k+(start?1:0),initial.length);
			before[c.source]=c.arrayStorage && cast(VectorTy)typeForDecl(c.entry)?rememberVector(slot):slot;
		}
		auto current=enterBlock(body,before);
		if(indexVar){
			auto t=typeName(typeForDecl(indexVar),current);
			current[indexVar]=t=="𝔹"?"("~ix~"≠0)":t=="ℕ"?"floorN("~ix~")":t=="ℤ"?ix:"("~ix~":"~t~")";
		}
		string again(Env live){
			auto saved=insideLoopStep;
			insideLoopStep=true;
			scope(exit) insideLoopStep=saved;
			auto enclosing=queryFrame.visits;
			if(countVisits) queryFrame.visits=enclosing~QueryVisit(sourceLoop,ordinal,null,body,target.loop is sourceLoop);
			scope(exit) queryFrame.visits=enclosing;
			auto prior=statements(body.s,live,resultType,(Env updated){
				string[] args;
				if(start) args~=increment(ix);
				foreach(c;carried){
					auto value=splitValue(c.exit,updated);
					enforce(value.length,"unbound PSI loop back edge: "~c.exit.getName);
					auto type=typeForDecl(c.entry);
					if(c.arrayStorage) type=vectorStorage(type);
					auto back=coerceValue(value,typeForDecl(c.exit),type,updated);
					enforce(back !in sizedVectors,"loop changes a native vector into a runtime lookup array");
					args~=back;
				}
				if(countVisits) args~="("~ordinal~"+1)";
				return args.length?rec~"("~pack(args)~")":rec;
			});
			if(target.loop is sourceLoop && target.part is body){
				queryFrame.visits=enclosing~QueryVisit(sourceLoop,ordinal,null,body);
				return "(if "~ordinal~"="~target.ordinal~" then "~target.reached(live)~" else "~prior~")";
			}
			return prior;
		}
		string finish(Env live){
			auto done=loopExit(body,outer,live);
			foreach(c;carried) done[c.merged]=splitValue(c.entry,live);
			return next(done);
		}
		if(!structural && condition && !insideLoopStep && !sourceStage && !countVisits && !carriesVector)
			if(auto law=finiteLoopLaw(body,condition,resultType,outer,carried,state,&finish))
				return law;
		// A step maps the kernel for the remaining iterations to a kernel
		// for one more iteration. Only a back edge calls its argument. This
		// keeps early returns, faults and observations in source order, with
		// one copy each of the body and the exit regardless of trip count.
		if(start && !insideLoopStep && !sourceStage && !countVisits && !carriesVector && !boundedRecordTraversal(body)){
			auto trips=shortLoopCount(sourceLoop,outer);
			import std.algorithm : all;
			size_t first;
			if(carried.all!(c=>!!cast(ArrayTy)typeForDecl(c.entry)) &&
					literalArrayLoop(cast(ForExp)sourceLoop,outer,trips,first)){
				// Follow the ordinary loop's SSA edges, including coercions at
				// the entry and back edge. Only fallthrough visits the next body.
				string visit(int i,Env input){
					auto live=enterBlock(body,input);
					if(i==trips) return finish(live);
					auto index=typeName(typeForDecl(indexVar),live);
					live[indexVar]=index=="𝔹" ? (first+i?"true":"false") : text("(",first+i,":",index,")");
					return statements(body.s,live,resultType,(Env updated){
						auto back=outer.dup;
						foreach(c;carried){
							auto value=splitValue(c.exit,updated);
							back[c.source]=coerceValue(value,typeForDecl(c.exit),typeForDecl(c.entry),updated);
						}
						return visit(i+1,back);
					});
				}
				auto seed=outer.dup;
				// The first iteration may widen a fixed vector into an array.
				string[] added;
				foreach(k,c;carried){
					auto v=initial[k+1];
					seed[c.source]=v;
					if(auto fields=typeForDecl(c.source).isTupleTy) if(v !in arraySizes){
						arraySizes[v]=ArraySizes(fields.length,fields.length);
						added~=v;
					}
				}
				scope(exit) foreach(v;added) arraySizes.remove(v);
				return visit(0,seed);
			}
			if(trips>=0 && smallLoopBody(body,trips)){
				// The repeat counter is positive on every back edge. A
				// truncated subtraction would branch again at each step.
				if(cast(RepeatExp)sourceLoop) increment=(string i)=>"floorN("~i~"-1)";
				auto step=fresh();
				auto stateResult="("~stateType~"→"~kernelType(typeName(resultType,outer))~")";
				auto kernel="λ("~state~":"~stateType~").";
				auto end=finish(current);
				auto bodyStep=again(current);
				// A recursive function can also be called by the loop body
				// or its exit. Keep these calls out of function arguments.
				if(recursive.byValue.any!(used=>used)){
					auto guarded=test(current,ix,(Env _)=>bodyStep,(Env _)=>end);
					return sourceFixed(rec,kernel~guarded,typeName(resultType,outer),stateType)~"("~pack(initial)~")";
				}
				auto exit=kernel~end;
				auto advance="λ("~rec~":"~stateResult~")."~kernel~bodyStep;
				foreach(_;0..trips) exit=step~"("~exit~")";
				return "(λ("~step~":"~stateResult~"→"~stateResult~")."~exit~")("~advance~")("~pack(initial)~")";
			}
		}
		if(!structural && !insideLoopStep && !sourceStage && !countVisits && !carriesVector){
			// A fixed range whose index is never read has the same transition
			// on every visit. Early returns are absorbing in finiteRepeat.
			auto count=shortLoopCount(sourceLoop,outer,512);
			if(count>0 && (!indexVar || !containsInScope(body,(Expression e){
				auto id=cast(Identifier)e;
				return id && id.meaning && id.meaning.isSplitFrom(indexVar);
			})))
				if(auto law=finiteLoopLaw(body,null,resultType,outer,carried,state,&finish,count)) return law;
		}
		string bodyTerm;
		if(conditionQuery){
			auto enclosing=queryFrame.visits;
			queryFrame.visits=enclosing~QueryVisit(sourceLoop,ordinal,null,condition,target.loop is sourceLoop && target.part is condition);
			scope(exit) queryFrame.visits=enclosing;
			string outcome(Env live,Fallthrough branch){
				auto saved=queryFrame.visits;
				queryFrame.visits=enclosing;
				scope(exit) queryFrame.visits=saved;
				return branch(live);
			}
			bodyTerm=test(current,ix,(Env live)=>outcome(live,&again),(Env live)=>outcome(live,&finish));
			if(target.loop is sourceLoop && target.part is condition){
				queryFrame.visits=enclosing~QueryVisit(sourceLoop,ordinal,null,condition);
				bodyTerm="(if "~ordinal~"="~target.ordinal~" then "~target.reached(current)~" else "~bodyTerm~")";
			}
		}else bodyTerm=test(current,ix,&again,&finish);
		auto distType=kernelType(typeName(resultType,outer));
		if(target.loop is sourceLoop) fuel=target.ordinal~"+1";
		if(fuel && (countVisits || boundedRecordTraversal(body) || (carriesVector && !sourceStage))){
			auto fnType="("~stateType~"→"~distType~")";
			return stagedCall(rec,"λ("~state~":"~stateType~")."~bodyTerm,fnType,
				typeName(resultType,outer),stateType,fuel,pack(initial));
		}
		auto element=typeName(resultType,outer);
		if(!initial.length) return sourceFixed(rec,bodyTerm,element);
		return sourceFixed(rec,"λ("~state~":"~stateType~")."~bodyTerm,element,stateType)~"("~pack(initial)~")";
	}

	private string forLoop(ForExp f, Env env, Expression resultType, Fallthrough next,QueryVisit target){
		auto r=f.aggr.isRange;
		enforce(!!r,"expected lowered PSI range iterator");
		return stateValue(r.left,env,(string lv,Env left)=>stateValue(r.right,left,(string uv,Env right){
			auto l=isNumericTy(r.left.type)==NumericType.Bool?coerceValue(lv,r.left.type,ℕt(),env):lv;
			auto u=isNumericTy(r.right.type)==NumericType.Bool?coerceValue(uv,r.right.type,ℕt(),env):uv;
			string range(string stepValue,Env entry){
				auto s=r.step?coerceValue(stepValue,r.step.type,ℤt(),env):stepValue;
				string first;
				auto indexType="ℤ";
				if(!r.step){
					first=r.leftExclusive?"(floor("~l~")+1)":"(-floor(-("~l~")))";
				}else{
					// PSI aligns a stepped range with the closed endpoint, or the
					// integer midpoint when both endpoints have the same inclusivity.
					auto anchor=r.leftExclusive==r.rightExclusive?"floor(("~l~"+"~u~")/2)":r.leftExclusive?u:l;
					auto delta="("~anchor~"-"~l~")";
					auto adj="("~delta~"-"~s~"*floor("~delta~"/"~s~"))";
					if(r.leftExclusive) adj="(if "~adj~"=0 then "~s~" else "~adj~")";
					first="("~l~"+"~adj~")";
					if(isSubtype(typeForDecl(f.loopVar),ℤt())) first="floor("~first~")";
					else indexType=typeName(typeForDecl(f.loopVar),env);
				}
				auto lowered=loop(f.bdy,entry,resultType,next,first,indexType,
					(string i)=>"("~i~"+"~s~")",f.loopVar,
					(Env current,string i,Fallthrough yes,Fallthrough no){
						auto up=i~(r.rightExclusive?"<":"≤")~u;
						auto down=u~(r.rightExclusive?"<":"≤")~i;
						auto cond=r.step?"(if 0<"~s~" then "~up~" else "~down~")":up;
						return "(if "~cond~" then "~inRangeBody(f,entry,current,yes)~" else "~no(current)~")";
					},null,f,target,!r.step?"floorN(max(0,"~
						(r.rightExclusive?"-floor(-("~u~"))":"(floor("~u~")+1)")~"-("~first~")))+1":null);
				if(!r.step) return lowered;
				if(auto n=r.step.asIntegerConstant(true)) if(n.get()!=0) return lowered;
				return "(if "~s~"=0 then "~fault(typeName(resultType,env))~" else "~lowered~")";
			}
			return r.step?stateValue(r.step,right,&range):range("1",right);
		}));
	}
}
