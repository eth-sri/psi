// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymstatements;

mixin template QStatements(){
	import qsymobserve : QObserve, unscopedStatement, observationOperand, graphObservation;
	import qsymqueries : QueryVisit;
	mixin QObserve!();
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

	// The checker permits a branch's length to agree with the merged
	// length only under the facts in that branch. A runtime row preserves
	// the checked length across the join without a new bounds assertion.
	private Env leaveBlock(CompoundExp b, Env outer, Env inner){
		if(!b.blscope_) return inner;
		auto next=outer.dup;
		foreach(d,old;outer) if(auto changed=d in inner) if(*changed!=old) next[d]=*changed;
		// Read the witnesses while the branch locals that define them still
		// exist. Multiple outputs can depend on the same witness.
		if(auto bs=cast(BlockScope)b.blscope_) foreach(w;bs.mergeWitnesses)
			next[w[0]]=dimension(w[1],inner);
		foreach(d;b.blscope_.mergedVars)
			if(auto value=splitValue(d,inner)){
				auto from=typeForDecl(d), to=typeForDecl(d.mergedInto);
				auto storage=fieldStorage(to,outer);
				next[d.mergedInto]=fieldValue(coerceValue(value,from,storage,inner),to,outer);
			}
		return next;
	}

	private string statements(Expression[] seq, Env env, Expression resultType, Fallthrough next){
		if(!seq.length) return next(env);
		if(seq.length>=2){
			auto first=unscopedStatement(seq[0]), second=unscopedStatement(seq[1]);
			if(auto bound=cast(DefineExp)first){
				string afterPair(Env updated){ return statements(seq[2..$],updated,resultType,next); }
				if(auto ret=cast(ReturnExp)second){
					if(ret.e && ret.e.type is resultType && !updatingMethod)
						if(auto d=observedCall(cast(CallExp)observationOperand(ret.e),env,bound)) return d;
				}
				if(auto store=cast(DefineExp)second){
					if(auto d=observedCall(cast(CallExp)observationOperand(store.e2),env,bound,store,&afterPair)) return d;
				}
				if(auto o=cast(CObserveExp)second){
					if(auto d=observedAssignment(first,o,env,&afterPair)) return d;
				}
				if(seq.length>=3) if(auto mapping=cast(DefineExp)second){
					if(auto d=observedMapping(first,mapping,unscopedStatement(seq[2]),env,
							(Env updated)=>statements(seq[3..$],updated,resultType,next))) return d;
				}
				auto graph=graphObservation(seq);
				if(graph.site) if(auto d=observedGraph(graph,env,
						(Env updated)=>statements(seq[graph.end..$],updated,resultType,next))) return d;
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

		auto merged=receiverRoots(i,env,updatingMethod);
		foreach(branch;[i.then,i.othw]) foreach(d;branch.blscope_.mergedVars){
			auto outVar=d.mergedInto;
			if(!outVar || !cast(VarDecl)outVar) return null;
			if(!merged.canFind(outVar)) merged~=outVar;
		}
		if(auto bs=cast(BlockScope)i.then.blscope_) foreach(w;bs.mergeWitnesses)
			if(!merged.canFind(w[0])) merged~=w[0];
		merged.sort!((a,b)=>a.getName<b.getName);
		Expression[] types;
		foreach(d;merged){
			auto t=typeForDecl(d);
			if(!t) return null;
			// A specialization handle or a state-dependent type is not a
			// component of a fixed qsym product.
			if(auto ft=cast(ProductTy)t) if(ft.isSquare) return null;
			t=fieldStorage(t,env);
			foreach(id;t.freeIdentifiers) if(merged.canFind(id.meaning) && !isUnionWitness(id.meaning)) return null;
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
				if(v && runtimeRow(typeForDecl(d),env)) if(auto row=*v in sizedVectors) v=row;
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
			foreach(k,d;merged)
				after[d]=fieldValue(argAt(state,k,merged.length),typeForDecl(d),env);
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
		if(!start) checkObservationInputs(fd);
		auto savedMethod=updatingMethod;
		if(updatingMethod !is fd) updatingMethod=null;
		scope(exit) updatingMethod=savedMethod;
		auto savedFrame=queryFrame;
		queryFrame=QueryFrame(fd,env);
		import qsymqueries : VisitPlan;
		scope(exit) queryFrame=savedFrame;
		if(fd.isConstructor) return constructorBody(fd,env,savedMethod);
		if(!start && hasScopeQuery(fd)) queryFrame.plan=VisitPlan.build(fd.body_);
		auto resultType=updatingMethod?methodResultType(fd):resultAs?resultAs:fd.ret;
		auto body=block(fd.body_,env,resultType,(Env after){
			if(fd.ret==unit) return point(updatingMethod?pack([pack(null),after[fd.context]]):pack(null));
			// Type checking proves this continuation unreachable (e.g. while true).
			enforce(definitelyReturns(fd.body_),"non-unit PSI function falls through: "~fd.getName);
			return reject(typeName(resultType,env));
		},start);
		return queryFrame.bindPrefixes(body);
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
				if(array && fill.output && valueType.isTupleTy && !cast(VectorTy)valueType){
					import qsymshape : NeedNativeVector;
					throw new NeedNativeVector;
				}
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
				if(auto array=rowType(to)){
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

	private string bindPattern(Expression lhs, string value, Expression type, ABinaryExp binding,
		Env env, Fallthrough next){
		import std.conv : text;
		if(auto ann=cast(TypeAnnotationExp)lhs){
			// A remaining annotation on an assignment describes the lvalue.
			// The checker gives its replacement the type of the RHS component.
			// In a definition the annotation instead types the new binding.
			if(cast(AAssignExp)binding) return bindPattern(ann.e,value,type,binding,env,next);
			return bindPattern(ann.e,coerceValue(value,type,ann.type,env),ann.type,binding,env,next);
		}
		if(auto cat=cast(CatExp)lhs){
			auto a=rowType(type);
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
				return bindPattern(cat.e1,piece(cat.e1,0,mid),cat.e1.type,binding,env,(Env inner)=>
					bindPattern(cat.e2,piece(cat.e2,mid,fields.length),cat.e2.type,binding,inner,next));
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
				if(auto sub=rowType(part.type))
					return arraySlice(arr,start,end,elementType);
				auto fields=part.type.isTupleTy;
				enforce(fields !is null,"nonconstant fixed vector length in qsym array split");
				string[] values;
				foreach(j;0..fields.length) values~=coerceValue(arrayEntry(arr,text("(",start,"+",j,")")),elem,fields[j],env);
				return "("~tupleValue(values)~":"~typeName(part.type,env)~")";
			}
			auto fits=nl&&nr?"("~nl~"+"~nr~")="~n:(nl?nl:nr)~"≤"~n;
			// Evaluate both split results before any assignments. A partial
			// lookup in a discarded component must still be evaluated.
			auto first=fresh(), second=fresh();
			auto body=bindPattern(cat.e1,first,cat.e1.type,binding,env,(Env inner)=>
				bindPattern(cat.e2,second,cat.e2.type,binding,inner,next));
			auto result="(λ("~first~":"~typeName(cat.e1.type,env)~").(λ("~second~":"~
				typeName(cat.e2.type,env)~")."~body~")("~piece(cat.e2,mid,n)~"))("~piece(cat.e1,"0",mid)~")";
			return guardBounds(fits,result,answerType);
		}
		auto tuple=cast(TupleExp)lhs;
		auto vector=cast(VectorExp)lhs;
		if(tuple||vector){
			auto pieces=tuple?tuple.e:vector.e;
			if(auto row=value in sizedVectors){
				value=*row;
				type=vectorStorage(type);
			}
			auto a=rowType(type), v=cast(VectorTy)type;
			auto fields=type.isTupleTy;
			enforce(a||v||fields,"qsym cannot unpack "~type.toString());
			// A row stores a partial lookup. Read the entire product once,
			// before any target is updated, including discarded components.
			if(a && !fields && pieces.length){
				auto fixed=vectorTy(a.next,pieces.length);
				auto name=fresh(), carrier=typeName(fixed,env);
				string[] entries;
				foreach(i;0..pieces.length) entries~=arrayEntry(value,text(i));
				auto body=bindPattern(lhs,name,fixed,binding,env,next);
				auto run="(λ("~name~":"~carrier~")."~body~")("~tupleValue(entries)~":"~carrier~")";
				return guardBounds(text(arrayLength(value),"=",pieces.length),run,answerType);
			}
			string project(size_t i,Env inner){
				if(i==pieces.length) return next(inner);
				auto ty=a?a.next:v?v.next:fields[i];
				auto x=a?arrayEntry(value,text(i)):text("get(",value,",",i,")");
				if(!a) x=fieldValue(x,ty,env);
				return bindPattern(pieces[i],x,ty,binding,inner,(Env after)=>project(i+1,after));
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
		auto update=cast(AAssignExp)binding;
		auto changes=update?update.replacements:(cast(DefineExp)binding).replacements;
		if(cast(FieldExp)lhs || cast(IndexExp)lhs)
			return withAddress(lhs,changes,env,next,(string _,Expression from,Expression to,WriteBack store)=>
				store(coerceValue(value,type,to,env)));
		auto id=cast(Identifier)lhs;
		enforce(!!id,"unsupported qsym assignment target: "~lhs.toString());
		auto updated=env.dup;
		updated[destination(id,changes)]=value;
		return next(updated);
	}

	private string assignment(ABinaryExp binding, Expression rhs,
		Env env, Fallthrough next){
		auto lhs=binding.e1;
		string assign(string v,Env updated){
			ArraySizes length;
			bool remember=cast(ArrayTy)rhs.type && v !in arraySizes && !hasReceiverCall(rhs) &&
				arraySizeRange(rhs,env,length);
			if(remember) arraySizes[v]=length;
			scope(exit) if(remember) arraySizes.remove(v);
			return bindPattern(lhs,v,rhs.type,binding,updated,next);
		}
		if(cast(Identifier)lhs){
			// Bind a type in the lexical environment, without constructing
			// a distribution over types. Static aliases have no effects.
			if(auto t=staticTypeValue(rhs)) return assign(typeName(unfoldTypeVariables(t),env),env);
			if(cast(TypeTy)rhs.type){
				auto type=withoutForwarding(rhs);
				// The checker unfolds a type function only on safe arguments,
				// e.g. the witness it introduced for the draw in Vec(roll()).
				if(cast(CallExp)type) type=type.eval();
				// Evaluate a non-static length once, even for an unused alias.
				if(auto v=cast(VectorTy)type)
					return stateValue(v.num,env,(string n,Env after)=>
						assign("("~typeName(unfoldTypeVariables(v.next.eval()),env)~")^("~
							coerceValue(n,v.num.type,ℕt(),after)~")",after));
			}
			if(auto vector=storeSizedVector(rhs,env,&assign)) return vector;
		}
		if(auto generic=selectGeneric(rhs,env,&assign)) return generic;
		return stateValue(rhs,env,&assign);
	}

	private string statement(Expression e, Env env, Expression resultType, Fallthrough next){
		import astopt : trace;
		import std.stdio : writeln;
		if(trace) writeln("statement: ",e);
		if(queryFrame.reachingQuery) if(auto r=cast(ReturnExp)e) return returnBeforeQuery(r,resultType,env);
		auto savedStateAnswer=stateAnswer;
		stateAnswer=resultType;
		scope(exit) stateAnswer=savedStateAnswer;
		if(auto b=cast(CompoundExp)e) return block(b,env,resultType,next);
		import std.meta : AliasSeq;
		static foreach(T;AliasSeq!(DefineExp,AssignExp)) if(auto d=cast(T)e){
			if(d.witnesses.length)
				return stateValue(d.e2,env,(string v,Env after){
					auto inner=after.dup;
					auto member=openPackage(v,d.witnesses,d.opened,inner);
					auto key=inner[d.witnesses[$-1]];
					bool opening=d.opened.length>=2 && cast(ArrayTy)d.opened[$-2] && key !in lengthRoots;
					if(opening) lengthRoots[key]=member;
					scope(exit) if(opening) lengthRoots.remove(key);
					ArraySizes size;
					bool known=cast(ArrayTy)d.e2.type && v !in arraySizes && !hasReceiverCall(d.e2) &&
						arraySizeRange(d.e2,env,size);
					if(known) arraySizes[v]=size;
					scope(exit) if(known) arraySizes.remove(v);
					return bindPattern(d.e1,member,d.opened[$-1],d,inner,next);
				});
			return assignment(d,d.e2,env,next);
		}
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
						return assignment(a,update.operation,env,next);
					}
				}
			}
		}
		if(auto r=cast(ReturnExp)e){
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
				"(if "~c~" then "~withRankGuard(o.e,true,after,()=>next(after))~" else "~reject(typeName(resultType,env))~")");
		}
		if(auto a=cast(AssertExp)e){
			import astopt : noCheck;
			if(noCheck||isTrue(a.e)) return next(env);
			if(isFalse(a.e)) return fault(typeName(resultType,env));
			return stateValue(a.e,env,(string c,Env after)=>"(if "~c~" then "~withRankGuard(a.e,true,after,()=>next(after))~" else "~fault(typeName(resultType,env))~")");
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
	private int shortLoopCount(Expression loop,Env env){
		import qsymshape : loopUnrollThreshold;
		import util : ℤ, floordiv, floormod;
		if(auto r=cast(RepeatExp)loop){
			size_t n;
			return staticNatural(r.num,env,n) && n<=loopUnrollThreshold ? cast(int)n : -1;
		}
		auto f=cast(ForExp)loop;
		if(!f) return -1;
		auto range=f.aggr.isRange;
		bool known(Expression e,out ℤ value){
			size_t n;
			auto length=lengthLocation(e,env);
			if(length.root && !length.fields.length) if(auto size=length.root in arraySizes)
				if(size.first==size.last){
					value=ℤ(size.first);
					return true;
				}
			if(staticNatural(e,env,n)){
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
		foreach(int i;0..loopUnrollThreshold+1){
			if((step>0?index>u:index<u) || (range.rightExclusive && index==u)) return i;
			index+=step;
		}
		return -1;
	}

	// A type can decay on the first analysis of a loop, e.g. x : T^n
	// becomes T[] when only n is updated. On the final iteration x no
	// longer depends on n, so no split or back-edge slot remains for x.
	// Recover the zero-iteration input of that merge. Widen its value
	// once, before evaluating either the body or the loop continuation.
	private Env loopEntry(CompoundExp body, Env outer){
		if(!body.blscope_) return outer;
		Env entry;
		foreach(d;body.blscope_.rnsymtab.liveValues()) if(d !in outer)
			foreach(incoming;d.mergedFrom){
				auto arm=cast(BlockScope)incoming.scope_;
				if(!arm || !arm.isLoopEntry || !arm.supersededIteration || arm.parent !is body.blscope_.parent) continue;
				auto source=incoming.splitFrom;
				if(auto v=splitValue(source,outer)){
					if(!entry) entry=outer.dup;
					entry[d]=coerceValue(v,typeForDecl(source),typeForDecl(d),outer);
					break;
				}
			}
		return entry?entry:outer;
	}

	private string iterationStatement(Expression e,Env env,Expression resultType,Fallthrough next,QueryVisit target=QueryVisit.init){
		if(auto w=cast(WhileExp)e)
			return loop(w.bdy,loopEntry(w.bdy,env),resultType,next,null,null,null,null,
				(Env current,string _,Fallthrough yes,Fallthrough no)=>stateValue(w.cond,current,
					(string c,Env after)=>"(if "~c~" then "~yes(after)~" else "~no(after)~")"),w.cond,w,target);
		if(auto r=cast(RepeatExp)e){
			env=loopEntry(r.bdy,env);
			if(auto n=r in queryFrame.plan.repeats) return visitRepeat(r,env,resultType,next,*n);
			auto count=smallRepeat(r);
			if(count==0) return next(loopExit(r.bdy,env,env));
			// A single visit still enters the checked loop state. In
			// particular an initially integral variable may become real.
			// Scope queries without a back edge use their ordinary site.
			if(count==1 && containsInScope(r.bdy,(e)=>isScopeQuery(e)))
				return block(r.bdy,env,resultType,next);
			return stateValue(r.num,env,(string n,Env after)=>loop(r.bdy,after,resultType,next,
				"floorN(max(0,"~coerceValue(n,r.num.type,ℤt(),env)~"))","ℕ",
				(string i)=>"("~i~" sub 1)",null,
				(Env current,string i,Fallthrough yes,Fallthrough no)=>"(if "~i~"=0 then "~no(current)~" else "~yes(current)~")",null,r,target,"floorN(max(0,"~coerceValue(n,r.num.type,ℤt(),env)~"))+1"));
		}
		if(auto f=cast(ForExp)e) return forLoop(f,loopEntry(f.bdy,env),resultType,next,target);
		return null;
	}

	// Loop exits name merged SSA variables even when the body runs zero times.
	private Env loopExit(CompoundExp body,Env outer,Env live){
		auto done=outer.dup;
		foreach(d;body.blscope_.splitVars){
			// Follow the value to its actual declaration. With zero visits
			// the split slot has never been populated, and the outer value
			// can still need widening to the merged type.
			auto source=d;
			while(source && source !in live) source=source.splitFrom;
			if(!source) continue;
			foreach(outgoing;body.blscope_.mergedVars)
				if(outgoing.getId==d.getId)
					done[outgoing.mergedInto]=coerceValue(live[source],typeForDecl(source),typeForDecl(outgoing.mergedInto),live);
		}
		return done;
	}

	private struct Carried{
		Declaration source, entry, exit, merged;
		bool arrayStorage;
	}

	// A back edge of a residual loop must remain a direct kernel call.
	// Passing it inside a continuation to a composed step would make the
	// syntactic admissibility check treat it as a possible inspection.
	private bool insideLoopStep;
	bool preferRowLoops, keptRowLoop;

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
		foreach(d;receiverRoots(body,outer,updatingMethod)~receiverRoots(condition,outer,updatingMethod)){
			if(carried.any!(c=>c.source is d)) continue;
			carried~=Carried(d,d,d,d);
		}
		auto rec=fresh(), state=fresh();
		string[] componentTypes, initial;
		if(start){
			componentTypes~=indexType;
			initial~=start;
		}
		bool carriesVector, carriesArray;
		foreach(ref c;carried){
			auto value=splitValue(c.source,outer);
			c.arrayStorage=(value in sizedVectors) !is null;
			carriesVector|=c.arrayStorage;
			auto type=typeForDecl(c.entry);
			if(c.arrayStorage) type=vectorStorage(type);
			carriesArray|=cast(ArrayTy)type !is null;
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
		// A bounded iteration is a fold of the source step. Share the step
		// syntactically, including its draws, without inspecting its outcomes.
		// Retain a growing row in the loop state. Substituting each
		// continuation would duplicate the nested lookups at every step.
		bool returnsVector=cast(ForExp)sourceLoop && carriesArray && cast(VectorTy)resultType;
		import qsymshape : keepRowLoop;
		bool rowKernel=carriesVector && !insideLoopStep && !sourceStage && !countVisits &&
			!boundedRecordTraversal(body) && preferRowLoops && keepRowLoop(cast(ForExp)sourceLoop,resultType);
		if(rowKernel) keptRowLoop=true;
		if(start && !insideLoopStep && !sourceStage && !countVisits && !carriesVector && !returnsVector && !boundedRecordTraversal(body)){
			auto trips=shortLoopCount(sourceLoop,outer);
			if(trips>=0 && preferRowLoops && keepRowLoop(cast(ForExp)sourceLoop,resultType))
				keptRowLoop=true;
			else if(trips>=0){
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
		if(fuel && (countVisits || boundedRecordTraversal(body) || (carriesVector && !sourceStage && !rowKernel))){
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
