module qsymexpr;

// Expression judgements evaluate to distributions. Applications, tuples and
// primitives all use the same left-to-right, call-by-value sequencing rule.
mixin template QExpressions(){
	import ast.expression, ast.declaration, ast.type;
	import ast.semantic_ : BuiltIn, isBuiltIn, isBuiltInCall, isPreludeCall, isPreludeSymbol;
	import std.conv : text, to;
	import std.array : join;
	import std.exception : enforce;

	private static string tupleValue(string[] xs){
		return "("~xs.join(",")~(xs.length==1?",":"")~")";
	}

	string coerceValue(string v,Expression from,Expression to,Env env){
		if(auto array=v in sizedVectors){
			if(auto row=rowType(to)) return coerceValue(*array,vectorStorage(from),row,env);
			if(cast(VectorTy)to && !isEqual(from,to,null))
				return rememberVector(coerceValue(*array,vectorStorage(from),vectorStorage(to),env));
		}
		if(from is to || isEqual(from,to,null)) return v;
		if(cast(BottomTy)from){
			// An empty carrier has a unique partial map to every result type.
			return "(λ("~fresh()~":Empty).undefined("~typeName(to,env)~"))("~v~")";
		}
		if(cast(UnionTy)from || cast(UnionTy)to) return unionConversion(v,from,to,env);
		if(openedVector(from) || openedVector(to))
			return coerceValue(v,openedVector(from)?vectorStorage(from):from,openedVector(to)?vectorStorage(to):to,env);
		auto fromD=cast(CallExp)from, toD=cast(CallExp)to;
		if(fromD && toD && isPreludeSymbol(cast(Identifier)fromD.e)=="Distribution" &&
				isPreludeSymbol(cast(Identifier)toD.e)=="Distribution")
			return sequence(v,typeName(fromD.arg,env),typeName(toD.arg,env),
				(x)=>point(coerceValue(x,fromD.arg,toD.arg,env)));
		if(auto array=cast(ArrayTy)to) return arrayCoercion(v,from,array,env);
		if(auto array=cast(ArrayTy)from) if(auto vec=cast(VectorTy)to){
			auto targets=tupleFields(vec,env);
			if(targets){
				string[] items;
				foreach(i;0..targets.length)
					items~=coerceValue(arrayEntry(v,text(i)),array.next,targets[i],env);
				return "("~tupleValue(items)~":"~typeName(vec,env)~")";
			}
		}
		auto f=isNumericTy(from), t=isNumericTy(to);
		if(f && t){
			if(f==NumericType.Bool) return "(["~v~"]:"~typeName(to,env)~")";
			if(t<f) throw new Exception(text("qsym cannot coerce ",from," to ",to));
			return "("~v~":"~typeName(to,env)~")";
		}
		auto source=cast(FunTy)from, target=cast(FunTy)to;
		if(source && target){
			auto x=fresh();
			auto input=coerceValue(x,target.dom,source.dom,env);
			auto d="("~v~")("~input~")";
			return "(λ("~x~":"~typeName(target.dom,env)~")."~
				sequence(d,typeName(source.cod,env),typeName(target.cod,env),
					(z)=>point(coerceValue(z,source.cod,target.cod,env)))~")";
		}
		auto fields=tupleFields(from,env), targets=tupleFields(to,env);
		if(fields && targets && fields.length==targets.length){
			string[] items;
			foreach(i;0..fields.length)
				items~=coerceValue(text("get(",v,",",i,")"),fields[i],targets[i],env);
			return "("~tupleValue(items)~":"~typeName(to,env)~")";
		}
		if(typeName(from,env)==typeName(to,env)) return v;
		throw new Exception(text("qsym cannot coerce ",from," to ",to));
	}

	private string trivial(Expression e, Env env){
		if(auto bound=e in methodOperands) return *bound;
		if(auto hole=cast(PlaceholderExp)e) return parameter(hole.ident.name);
		if(auto value=specializedFunction(e,env)) return value;
		if(auto id=cast(Identifier)e){
			if(id.meaning) if(auto fd=cast(FunctionDef)id.meaning.canonicalSource){
				if(fd.isConstructor) if(auto sig=cast(FunTy)id.type)
					return recordConstructor(fd,sig,env);
				return functionValue(fd,env);
			}
			string boundValue(string value){
				if(auto closure=value in templates){
					auto fn=closure.function_;
					import qsymshape : uniformTypeFamily;
					enforce(fn.isSquare && (!genericClosure(fn,closure.captured).function_ || uniformTypeFamily(fn)),
						"first-class type abstraction requires a concrete instantiation");
					return functionValue(fn,closure.captured);
				}
				if(value in sizedVectors && fill.output && id.type.isTupleTy){
					import qsymshape : NeedNativeVector;
					throw new NeedNativeVector;
				}
				enforce(value !in sizedVectors,text("runtime-sized vector needs a length, index or array context at ",id.loc));
				return value;
			}
			for(auto decl=id.meaning;decl;decl=decl.splitFrom)
				if(auto value=decl in env) return boundValue(*value);
			if(id.meaning)
				if(auto value=id.meaning.canonicalSource in env) return boundValue(*value);
			if(isBuiltIn(id)==BuiltIn.π) return "π";
			if(auto value=id.getInitializer()) return trivial(value,env);
			return null;
		}
		if(auto l=cast(LiteralExp)e){
			if(auto s=l.asStringConstant()) return stringLiteral(s.get());
			if(auto n=l.asIntegerConstant()){
				if(e.type is Bool()) return n.get()==0?"false":"true";
				return "("~text(n.get())~":"~typeName(e.type,env)~")";
			}
			if(l.asImaginaryRationalConstant()) return "("~l.lit.str[0..$-1]~"*ⅈ:ℂ)";
			if(l.asRationalConstant()){
				if(e.type is Bool()) return l.asNaturalScientificValue()==1?"true":"false";
				return "("~l.lit.str~":"~typeName(e.type,env)~")";
			}
		}
		if(auto fn=cast(LambdaExp)e) return functionValue(fn.fd,env);
		if(cast(Type)e) return typeName(e,env);
		if(auto t=cast(TupleExp)e) if(!t.e.length) return "()";
		return null;
	}

	// The checker opens only the impure parts of a dependent argument.
	// Keep those bindings live through the caller's continuation, including
	// when the opening sits under a cast or one operand of an expression.
	private bool scalarOpening(Expression e){
		if(e in methodOperands) return false;
		if(auto o=cast(OpenExp)e) return o.scalar;
		if(auto a=cast(TypeAnnotationExp)e) return scalarOpening(a.e);
		if(auto u=cast(AUnaryExp)e) return scalarOpening(u.e);
		if(auto b=cast(ABinaryExp)e) return !cast(ALogicExp)e &&
			(scalarOpening(b.e1) || scalarOpening(b.e2));
		if(auto t=cast(TupleExp)e) foreach(x;t.e) if(scalarOpening(x)) return true;
		return false;
	}

	private string bindOpenedParts(Expression e,Env env,string delegate(string) k){
		Expression[] parts;
		if(auto a=cast(TypeAnnotationExp)e) parts=[a.e];
		else if(auto u=cast(AUnaryExp)e) parts=[u.e];
		else if(auto b=cast(ABinaryExp)e) parts=[b.e1,b.e2];
		else parts=(cast(TupleExp)e).e;
		string collect(size_t i){
			if(i==parts.length) return bindValue(e,env,k);
			auto part=parts[i];
			if(part in methodOperands) return collect(i+1);
			return bindValue(part,env,(v){
				methodOperands[part]=v;
				scope(exit) methodOperands.remove(part);
				return collect(i+1);
			});
		}
		return collect(0);
	}

	string bindValue(Expression e,Env env,string delegate(string) k){
		if(auto opening=cast(OpenExp)e) if(e !in methodOperands) return bindOpening(opening,env,k);
		if(scalarOpening(e)) return bindOpenedParts(e,env,k);
		if(auto v=trivial(e,env)){
			// A local bound directly to a literal has the same value as a
			// specialized parameter. Reassignment gives it a different key.
			size_t n;
			if(cast(LiteralExp)e && staticNatural(e,env,n)) naturalArguments[v]=n;
			return k(v);
		}
		auto d=expr(e,env);
		return sequence(d,typeName(projectedType(e,env),env),answerType,k);
	}

	// At an application boundary the expected domain can forget a vector's
	// dependent length. Construct a checked slice directly in that carrier.
	private string bindAs(Expression e,Expression wanted,Env env,string delegate(string) k){
		if(auto u=cast(UnionTy)wanted) if(!cast(UnionTy)e.type && !cast(BottomTy)e.type)
			return packUnion(e.type,u,env,(storage,emit)=>bindAs(e,storage,env,emit),k,statedType(e));
		if(auto literal=literalArray(e,wanted,env,k)) return literal;
		if(auto resolved=sizedVectorAs(e,wanted,env,k)) return resolved;
		if(auto let=cast(LetExp)e) if(auto src=let.isForward(true)) return bindAs(src,wanted,env,k);
		if(auto slice=cast(SliceExp)e) if(cast(ArrayTy)wanted && !slice.type.isTupleTy){
			auto d=sliceKernel(slice,wanted,env);
			return sequence(d,typeName(wanted,env),answerType,k);
		}
		if(auto t=cast(TupleExp)e) if(!isEqual(e.type,wanted,null)){
			auto fields=tupleFields(wanted,env);
			if(fields && fields.length==t.e.length) return bindProduct(t.e,wanted,fields,env,k);
		}
		return bindValue(e,env,(v)=>k(coerceValue(v,e.type,wanted,env)));
	}

	private string bindProduct(Expression[] items,Expression wanted,ITupleTy fields,Env env,string delegate(string) k){
		string collect(size_t i,string[] values){
			if(i==items.length) return k("("~tupleValue(values)~":"~typeName(wanted,env)~")");
			return bindAs(items[i],fieldStorage(fields[i],env),env,(v)=>collect(i+1,values~v));
		}
		return collect(0,[]);
	}

	private string sliceKernel(SliceExp slice, Expression wanted, Env env, bool lengthOnly=false){
		auto saved=answerType;
		answerType=typeName(wanted,env);
		scope(exit) answerType=saved;
		string bounds(string a,Expression sourceType,Env after){
			return bindValues([slice.l,slice.r],after,[],(values){
				auto l=coerceValue(values[0],slice.l.type,ℤt(),env);
				auto r=coerceValue(values[1],slice.r.type,ℤt(),env);
				auto start="floorN("~l~")", end="floorN("~r~")";
				auto array=cast(ArrayTy)sourceType;
				string value, size;
				auto input=tupleFields(sourceType,env);
				if(array) size=arrayLength(a);
				else if(input) size=text(input.length);
				else if(auto vec=cast(VectorTy)sourceType) size=dimension(vec.num,env);
				else throw new Exception(text("qsym needs a known source vector length at ",slice.loc));
				if(lengthOnly) value="("~end~" sub "~start~")";
				else if(auto target=rowType(wanted)){
					auto source=coerceValue(a,sourceType,target,env);
					value=arraySlice(source,start,end,typeName(target.next,env));
				}else if(auto target=tupleFields(wanted,env)){
					string[] items;
					auto first=slice.l.asIntegerConstant(true);
					foreach(j;0..target.length){
						auto idx=first?text(first.get()+j):text("(",start,"+",j,")");
						items~=array?arrayEntry(a,idx):"get("~a~","~idx~")";
					}
					value="("~tupleValue(items)~":"~answerType~")";
				}else throw new Exception(text("qsym needs a known result vector length at ",slice.loc));
				if(input){
					auto lo=slice.l.asIntegerConstant(true), hi=slice.r.asIntegerConstant(true);
					if(lo && hi && 0<=lo.get() && lo.get()<=hi.get() && hi.get()<=input.length) return point(value);
				}
				return guardBounds("0≤"~l~"∧"~l~"≤"~r~"∧"~r~"≤"~size,point(value),answerType);
			});
		}
		if(auto vec=cast(VectorTy)slice.e.type)
			if(auto v=sizedVector(slice.e,env,(string a,Env after)=>bounds(a,arrayTy(vec.next),after))) return v;
		return bindValue(slice.e,env,(a)=>bounds(a,slice.e.type,env));
	}

	private string bindValues(Expression[] xs,Env env,string[] vs,string delegate(string[]) k){
		if(!xs.length) return k(vs);
		return bindValue(xs[0],env,(v)=>bindValues(xs[1..$],env,vs~v,k));
	}

	// Contextual typing is important at a distribution boundary: δ(true)
	// and δ((1:ℕ)) inhabit different distribution types in qsym.
	string exprAs(Expression e,Expression wanted,Env env){
		if(cast(VectorTy)e.type && acceptsRow(wanted,env)){
			auto previous=answerType;
			answerType=typeName(wanted,env);
			scope(exit) answerType=previous;
			if(auto literal=literalArray(e,wanted,env,(v)=>point(v))) return literal;
			if(auto result=sizedVectorAs(e,wanted,env,(v)=>point(v))) return result;
		}
		if(auto a=cast(AssertExp)e) if(isFalse(a.e)){
			import astopt : noCheck;
			enforce(!noCheck || wanted is unit,text("unchecked assert(false) has no value of type ",wanted));
			return noCheck?point("()"):fault(typeName(wanted,env));
		}
		if(auto let=cast(LetExp)e) if(auto src=let.isForward(true)) return exprAs(src,wanted,env);
		if(auto slice=cast(SliceExp)e) if(cast(ArrayTy)wanted && !slice.type.isTupleTy) return sliceKernel(slice,wanted,env);
		if(e.type is wanted || isEqual(e.type,wanted,null)) return expr(e,env);
		auto saved=answerType;
		answerType=typeName(wanted,env);
		scope(exit) answerType=saved;
		if(cast(UnionTy)wanted || cast(TupleExp)e && wanted.isTupleTy) return bindAs(e,wanted,env,(v)=>point(v));
		return bindValue(e,env,(v)=>point(coerceValue(v,e.type,wanted,env)));
	}

	string expression(Expression e,Env env){ return expr(e,env); }

	string expr(Expression e, Env env){
		auto saved=answerType;
		answerType=typeName(projectedType(e,env),env);
		scope(exit) answerType=saved;
		if(auto opening=cast(OpenExp)e) return bindOpening(opening,env,(v)=>point(v));
		if(auto record=recordExpression(e,env)) return record;
		if(auto v=trivial(e,env)) return point(v);
		if(auto id=cast(Identifier)e) if(auto init=id.getInitializer()) return expr(init,env);
		if(auto a=cast(TypeAnnotationExp)e){
			auto source=isNumericTy(a.e.type), dest=isNumericTy(a.type);
			if(source>dest && dest>=NumericType.Bool && dest<=NumericType.ℤt && source<=NumericType.ℝ){
				return bindValue(a.e,env,(v){
					string ok, converted;
					if(dest==NumericType.Bool){
						ok=v~"=0∨"~v~"=1";
						converted="("~v~"=1)";
					}else{
						ok=source<=NumericType.ℤt?"true":"inZ("~v~")";
						if(dest==NumericType.ℕt) ok~="∧0≤"~v;
						converted=(dest==NumericType.ℕt?"floorN(":"floor(")~v~")";
					}
					return "(if "~ok~" then "~point(converted)~" else "~fault(typeName(a.type,env))~")";
				});
			}
			if(a.annotationType==TypeAnnotationType.coercion && rowType(a.e.type))
				if(auto vec=cast(VectorTy)a.type) if(!openedVector(vec) && tupleFields(vec,env))
					return bindValue(a.e,env,(v){
						auto valid=arrayLength(v)~"="~dimension(vec.num,env);
						auto value=point(coerceValue(v,a.e.type,vec,env));
						return "(if "~valid~" then "~value~" else "~fault(typeName(vec,env))~")";
					});
			return exprAs(a.e,a.type,env);
		}
		if(auto a=cast(AssertExp)e){
			import astopt : noCheck;
			if(noCheck || isTrue(a.e)) return point("()");
			return bindValue(a.e,env,(v)=>"(if "~v~" then "~point("()")~" else "~fault(answerType)~")");
		}
		if(auto le=cast(LetExp)e) return blockValue(new CompoundExp(le.s.s~le.e),env);
		if(auto b=cast(CompoundExp)e) return blockValue(b,env);
		if(auto t=cast(IteExp)e){
			string branch(CompoundExp b){
				if(b.s.length==1) return exprAs(b.s[0],e.type,env);
				return blockValue(b,env);
			}
			return bindValue(t.cond,env,(c)=>"(if "~c~" then "~withRankGuard(t.cond,true,env,()=>branch(t.then))~" else "~withRankGuard(t.cond,false,env,()=>branch(t.othw))~")");
		}
		if(auto c=cast(CallExp)e){
			if(c.argumentsFirst && c.arg !in methodOperands) return openedApplication(c,env);
			if(auto method=receiverMethod(c)){
				enforce(!changesReceiver(method),"direct receiver update requires a PSI state continuation");
				if(auto result=readOnlyCall(c,method,env)) return result;
			}
			// The PSI checker recognizes the one-argument zero-filled array on
			// a definition's RHS and gives the callee a type but no declaration.
			if(auto id=cast(Identifier)c.e) if(!id.meaning && id.name=="array" &&
					!c.isSquare && isSubtype(c.arg.type,ℕt()) && c.type==arrayTy(ℝ()))
				return bindValue(c.arg,env,(n)=>point(arrayInit(coerceValue(n,c.arg.type,ℕt(),env),"(0:ℝ)","ℝ")));
			// Keep the environments of a returned dimension abstraction
			// separate, as for an immediately applied curried function.
			if(auto fn=cast(FunTy)c.type) if(fn.isSquare)
				if(auto closure=curriedClosure(c,env,(GenericClosure value)=>
					point(functionValue(value.function_,value.captured)))) return closure;
			if(auto vector=vectorApplication(c,env)) return vector;
			if(auto vec=literalVector(c,env)) return vec;
			if(auto vec=fixedResult(c,env)) return vec;
			if(isBuiltInCall(c)==BuiltIn.readCSV) return csvKernel(c);
			if(auto value=appliedTemplate(c,env)) return value;
			if(auto value=callbackApplication(c,env)) return value;
			if(auto rec=rankedCall(c,env)) return rec;
			if(auto infer=inferenceCall(c,env)) return infer;
			if(auto query=queryExpression(c,env)) return query;
			if(isBuiltInCall(c)==BuiltIn.sampleFrom) return sampleExpr(c,env);
			if(auto d=certifiedContinuousSampler(c,env)) return d;
			if(auto d=observedCall(c,env)) return d;
			if(auto d=jointCall(c,env)) return d;
			auto builtin=isPreludeCall(c);
			// The prelude flip range assertion is decidable before translating
			// its body when both numerator and denominator are integer literals.
			if(builtin=="flip" || builtin=="bernoulli"){
				if(auto probability=literalProbability(c.arg)) return coinLaw(probability);
			}
			auto ft=cast(FunTy)c.e.type;
			enforce(ft !is null,text("qsym cannot apply ",c.e," at ",c.loc));
			// Polymorphic instantiation can specialize the result length even
			// when the body of the function still returns a row.
			return bindValue(c.e,env,(f)=>bindAs(c.arg,ft.dom,env,(a){
				auto result="("~f~")("~a~")";
				if(rowType(ft.cod) && cast(VectorTy)c.type && !openedVector(c.type) && tupleFields(c.type,env))
					return sequence(result,typeName(ft.cod,env),answerType,(v)=>point(coerceValue(v,ft.cod,c.type,env)));
				return result;
			}));
		}
		// Constant folding can turn a vector into a TupleExp whose fields
		// retain narrower literal types, e.g. 𝔹 for the first 1 in [1,2].
		// Both literal forms must convert to the checked element type.
		string literalProduct(Expression[] fields){
			if(auto t=tupleFields(e.type,env))
				foreach(i;0..t.length) if(fieldStorage(t[i],env) !is t[i])
					return bindProduct(fields,e.type,t,env,(v)=>point(v));
			return bindValues(fields,env,[],(vs){
				if(auto vt=cast(VectorTy)e.type)
					foreach(i,ref v;vs) v=coerceValue(v,fields[i].type,vt.next,env);
				return point("("~tupleValue(vs)~":"~typeName(e.type,env)~")");
			});
		}
		if(auto t=cast(TupleExp)e) return literalProduct(t.e);
		if(auto comp=cast(VectorForExp)e) return vectorComprehension(comp,env);
		if(auto vec=cast(VectorExp)e) if(cast(VectorTy)e.type) return literalProduct(vec.e);
		if(auto slice=cast(SliceExp)e) return sliceKernel(slice,e.type,env);
		if(auto i=cast(IndexExp)e){
			string readRow(string v,Env after){
				return bindValue(i.a,after,(string n){
					if(boundsFollowFromLoop(i,after)){
						auto index=isSubtype(i.a.type,ℕt())?n:"floorN("~n~")";
						return point(arrayEntry(v,index));
					}
					return checkedArrayIndex(v,n,i.a.type,after,answerType,(j)=>point(arrayEntry(v,j)));
				});
			}
			if(auto result=sizedVector(i.e,env,&readRow)) return result;
			if(rowType(i.e.type)) return bindValue(i.e,env,v=>readRow(v,env));
			return bindValue(i.e,env,(v)=>bindValue(i.a,env,(n){
				auto natural=isSubtype(i.a.type,ℕt());
				auto index=natural?coerceValue(n,i.a.type,ℕt(),env):"floorN("~n~")";
				auto fields=tupleFields(i.e.type,env);
				if(fields){
					if(auto idx=i.a.asIntegerConstant(true)){
						if(idx.get()<0 || idx.get()>=fields.length) return boundsFailure(answerType);
						auto j=idx.get().to!size_t;
						return point(coerceValue(text("get(",v,",",j,")"),fields[j],i.type,env));
					}
					if(cast(TupleTy)i.e.type){
						auto value=boundsFailure(answerType);
						foreach_reverse(j;0..fields.length){
							auto field=coerceValue(text("get(",v,",",j,")"),fields[j],i.type,env);
							auto key=natural?index:n;
							value=text("(if ",key,"=",j," then ",point(field)," else ",value,")");
						}
						return value;
					}
				}
				auto value=point("get("~v~","~index~")");
				string size;
				if(fields) size=text(fields.length);
				else if(auto vt=cast(VectorTy)i.e.type) size=trivial(vt.num,env);
				enforce(size.length,text("cannot determine vector length at ",i.loc));
				auto ok=index~"<"~size;
				if(!natural) ok="0≤"~n~"∧inZ("~n~")∧"~ok;
				return guardBounds(ok,value,answerType);
			}));
		}
		if(auto field=cast(FieldExp)e) if(field.f.name=="length" && !field.f.meaning){
			if(auto size=sizedVector(field.e,env,(string v,Env after)=>point(arrayLength(v)))) return size;
			if(auto slice=cast(SliceExp)field.e) return sliceKernel(slice,field.type,env,true);
			if(cast(ArrayTy)field.e.type) return bindValue(field.e,env,(v)=>point(arrayLength(v)));
			if(auto tt=tupleFields(field.e.type,env))
				return bindValue(field.e,env,(v)=>point("("~text(tt.length)~":ℕ)"));
		}
		if(auto u=cast(AUnaryExp)e) return bindValue(u.e,env,(v){
			if(cast(UNotExp)u) return point("not("~v~")");
			auto n=isNumericTy(u.e.type)==NumericType.Bool?coerceValue(v,u.e.type,ℕt(),env):v;
			if(cast(UPlusExp)u) return point(v);
			if(cast(UMinusExp)u) return point("(-("~n~"))");
			if(cast(UBitNotExp)u) return point("(-("~n~")-1:"~typeName(u.type,env)~")");
			throw new Exception(text("unsupported qsym unary operation at ",e.loc));
		});
		if(auto b=cast(ABinaryExp)e){
			import qsymfresh : uniformComparison;
			auto guard=uniformComparison(b);
			if(guard.op){
				auto yes=coinLaw(text("(",guard.probability(guard.yesCut),":ℝ)"));
				if(!guard.condition) return yes;
				auto no=coinLaw(text("(",guard.probability(guard.noCut),":ℝ)"));
				return bindValue(guard.condition,env,(v)=>"(if "~v~" then "~yes~" else "~no~")");
			}
			if(auto result=structuralComparison(b,env)) return result;
			if(cast(CatExp)b) return operandValue(b,b.e1,env,(string x,Env after)=>
				operandValue(b,b.e2,after,(string y,Env both)=>binaryExpr(b,x,y,both)));
			return bindValue(b.e1,env,(x){
				if(cast(AndThenExp)b) return "(if "~x~" then "~expr(b.e2,env)~" else "~point("false")~")";
				if(cast(OrElseExp)b) return "(if "~x~" then "~point("true")~" else "~expr(b.e2,env)~")";
				return bindValue(b.e2,env,(y)=>binaryExpr(b,x,y,env));
			});
		}
		throw new Exception(text("unsupported qsym expression ",e.kind," at ",e.loc));
	}

	// Arithmetic right shift reaches 0 or -1. At that point all remaining
	// bits equal the sign bit, including for operands of opposite signs.
	private string bitwiseValue(string op,string left,string right){
		auto f=fresh(), p=fresh();
		auto a="get("~p~",0)", b="get("~p~",1)";
		string tail(string x){ return "floor("~x~"/2)"; }
		string bit(string x){ return "("~x~"-2*"~tail(x)~"=1)"; }
		string sign(string x){ return "("~x~"=-1)"; }
		string done(string x){ return "("~x~"=0∨"~x~"=-1)"; }
		auto pair="(ℤ×ℤ)";
		auto next="(("~tail(a)~","~tail(b)~"):"~pair~")";
		auto kernel="(μ("~f~":"~pair~"→ℤ).λ("~p~":"~pair~").(if "~done(a)~"∧"~done(b)~
			" then -(["~sign(a)~op~sign(b)~"]:ℤ) else (["~bit(a)~op~bit(b)~"]:ℤ)+2*"~f~"("~next~")))";
		return kernel~"((("~left~","~right~"):"~pair~"))";
	}

	private string binaryExpr(ABinaryExp b,string l,string r,Env env){
		if(cast(CatExp)b){
			if(auto target=rowType(projectedType(b,env))){
				if(b.e1.type is unit || emptyArray(b.e1)) return point(coerceValue(r,b.e2.type,target,env));
				if(b.e2.type is unit || emptyArray(b.e2)) return point(coerceValue(l,b.e1.type,target,env));
				return point(arrayConcat(arrayCoercion(l,b.e1.type,target,env),
					arrayCoercion(r,b.e2.type,target,env),typeName(target.next,env)));
			}
			if(b.e1.type is unit) return point(r);
			if(b.e2.type is unit) return point(l);
			auto lhs=b.e1.type.isTupleTy, rhs=b.e2.type.isTupleTy;
			if(lhs && rhs){
				string[] items;
				auto outFields=b.type.isTupleTy;
				foreach(i;0..lhs.length) items~=coerceValue(text("get(",l,",",i,")"),lhs[i],outFields[i],env);
				foreach(i;0..rhs.length) items~=coerceValue(text("get(",r,",",i,")"),rhs[i],outFields[lhs.length+i],env);
				return point("("~tupleValue(items)~":"~typeName(b.type,env)~")");
			}
			throw new Exception(text("symbolic vector concatenation at ",b.loc));
		}
		string booleanOp;
		auto bits=b.e1.type is Bool() && b.e2.type is Bool();
		if(cast(AndExp)b || (bits && cast(BitAndExp)b)) booleanOp="∧";
		if(cast(OrExp)b || (bits && cast(BitOrExp)b)) booleanOp="∨";
		if(cast(XorExp)b || (bits && cast(BitXorExp)b)) booleanOp="≠";
		if(booleanOp) return point("("~l~booleanOp~r~")");

		string cmp;
		if(cast(LeExp)b) cmp="≤";
		if(cast(GeExp)b) cmp="≥";
		if(cast(LtExp)b) cmp="<";
		if(cast(GtExp)b) cmp=">";
		if(cast(EqExp)b) cmp="=";
		if(cast(NeqExp)b) cmp="≠";
		if(bits && cmp=="=") return point("eqB("~l~","~r~")");
		if(cmp && (!isNumericTy(b.e1.type) || (b.e1.type is Bool() && b.e2.type is Bool() && (cmp=="="||cmp=="≠"))))
			return point("("~l~cmp~r~")");

		string number(string v,Expression t){
			return t is Bool()?coerceValue(v,t,ℕt(),env):v;
		}
		auto x=number(l,b.e1.type), y=number(r,b.e2.type);
		if(cmp){
			return point("("~x~cmp~y~")");
		}
		if(cast(BitAndExp)b || cast(BitOrExp)b || cast(BitXorExp)b){
			auto op=cast(BitAndExp)b?"∧":cast(BitOrExp)b?"∨":"≠";
			auto value=bitwiseValue(op,x,y);
			if(b.type is Bool()) value="("~value~"≠0)";
			if(b.type is ℕt()) value="floorN("~value~")";
			return point(value);
		}
		string op;
		if(cast(AddExp)b) op="+";
		// A refined natural difference carries a static non-underflow proof.
		// Signed subtraction in qsym would widen the result to an integer.
		if(cast(SubExp)b) op=b.type is ℕt()?" sub ":"-";
		if(cast(MulExp)b) op="*";
		if(cast(DivExp)b) op="/";
		if(cast(PowExp)b) op="^";
		string result;
		// An Iverson bracket in qsym's surface product guards the entire
		// product. PSI evaluates both operands before multiplying, even
		// when one is a Boolean. Use strict multiplication in this case.
		if((op=="*" || op=="/") && (b.e1.type is Bool() || b.e2.type is Bool())
				&& isNumericTy(b.type)<=NumericType.ℝ){
			auto target=b.type is Bool()?ℕt():b.type;
			auto kind=["","","N","Z","Q","R"][isNumericTy(target)];
			auto lhs=coerceValue(x,b.e1.type is Bool()?ℕt():b.e1.type,target,env);
			auto rhs=coerceValue(y,b.e2.type is Bool()?ℕt():b.e2.type,target,env);
			if(op=="/") rhs="inv"~kind~"("~rhs~")";
			result="mul"~kind~"("~lhs~","~rhs~")";
		}else if(op) result="("~x~op~y~")";
		else if(cast(IDivExp)b){
			if(isSubtype(b.type,ℕt()) && isSubtype(b.e1.type,ℕt()) && isSubtype(b.e2.type,ℕt()))
				result="divN("~x~","~y~")";
			else result=(isSubtype(b.type,ℕt())?"floorN(":"floor(")~x~"/"~y~")";
		}else if(cast(ModExp)b){
			result="("~x~"-floor("~x~"/"~y~")*"~y~")";
			if(isSubtype(b.type,ℕt())) result="floorN("~result~")";
		}else if(cast(NSubExp)b){
			if(isSubtype(b.e1.type,ℕt()) && isSubtype(b.e2.type,ℕt())) result="("~x~" sub "~y~")";
			else result="floorN("~x~"-"~y~")";
		}else throw new Exception(text("unsupported qsym binary operation at ",b.loc));
		if(b.type is Bool()) result="("~result~"≠0)";
		else result="("~result~":"~typeName(b.type,env)~")";
		auto success=point(result);
		string valid;
		if((cast(DivExp)b || cast(IDivExp)b || cast(ModExp)b) && !isNonzero(b.e2,true))
			valid=y~"≠0";
		if(cast(NSubExp)b) valid=y~"≤"~x;
		if(cast(PowExp)b && isNumericTy(b.type)!=NumericType.ℂ){
			if(!isSubtype(b.e2.type,ℕt()) && !isPositive(b.e1,true)){
				valid="("~x~"≠0∨0≤"~y~")";
				// Negative bases need no integrality check for a signed integer exponent.
				if(!isSubtype(b.e2.type,ℤt())) valid~="∧(0≤"~x~"∨inZ("~y~"))";
			}
		}
		if(valid) return "(if "~valid~" then "~success~" else "~fault(typeName(b.type,env))~")";
		return success;
	}

	private string coinLaw(string probability){
		auto raw="addD(scaleD(1-"~probability~",δ(false)),scaleD("~probability~",δ(true)))";
		return liftRaw(raw,"𝔹");
	}

	// Only erase the prelude range assertion for a literal in its domain.
	// A narrowing coercion can fail even when its operand lies in [0,1].
	private string literalProbability(Expression e){
		if(auto a=cast(TypeAnnotationExp)e)
			return isSubtype(a.e.type,a.type)?literalProbability(a.e):null;
		if(auto d=cast(DivExp)e){
			if(!cast(LiteralExp)d.e1 || !cast(LiteralExp)d.e2) return null;
			auto n=d.e1.asIntegerConstant(), den=d.e2.asIntegerConstant();
			if(n && den && den.get()>0 && n.get()>=0 && n.get()<=den.get())
				return text("(",n.get(),"/",den.get(),":ℝ)");
		}
		if(auto l=cast(LiteralExp)e) if(auto n=l.asIntegerConstant())
			if(n.get()==0 || n.get()==1) return text("(",n.get(),":ℝ)");
		return null;
	}

	private string sampleExpr(CallExp c,Env env){
		import qsymsample : parseSampleLiteral;
		import samplefrom : Token, getToken;
		auto tuple=cast(TupleExp)c.arg;
		auto args=tuple?tuple.e:[c.arg];
		auto literal=args[0].asStringConstant();
		enforce(!!literal,"sampleFrom requires a literal kernel");
		auto source=literal.get(), spec=parseSampleLiteral(source);
		enforce(spec.parameters.length==args.length-1,"sampleFrom argument count mismatch");

		auto kind=getToken(source);
		import qsymtensorliteral : momentDerivative;
		if(kind==Token.none) if(auto m=momentDerivative(spec)){
			auto arrow=cast(FunTy)args[1+m.callback].type;
			enforce(c.type is ℝ() && arrow && arrow.dom is ℝ() && arrow.cod is ℝ() &&
				args[1+m.point].type is ℝ(),"a moment derivative requires a real callback and evaluation point");
			return bindValues(args[1..$],env,[],(vs){
				auto x=fresh(), y=fresh();
				auto draw="("~vs[m.callback]~")("~x~")";
				enforce(m.checked || !tagged, "an unchecked moment cannot integrate error markers");
				auto moment="massD(weightD(λ("~y~":ℝ)."~y~","~successPart(draw,"ℝ")~"))";
				return point("(derivR(λ("~x~":ℝ)."~moment~"))("~vs[m.point]~")");
			});
		}
		auto atom=kind==Token.none?pointLiteral(spec):PointLiteral.init;
		if(atom.point) {
			string lower(size_t i,Expression[] types,string[] values){
				if(i==args.length) return indexedAtom(spec,atom,types,values,c.type,env);
				auto arg=args[i];
				if(auto vec=cast(VectorTy)arg.type)
					if(auto row=sizedVector(arg,env,(string array,Env after)=>
						lower(i+1,types~arrayTy(vec.next),values~array))) return row;
				return bindValue(arg,env,(v)=>lower(i+1,types~arg.type,values~v));
			}
			return lower(1,[],[]);
		}
		return bindValues(args[1..$],env,[],(vs){
			string arg(size_t i){ return "("~vs[i]~")"; }
			string ret(string term){ return "δ(("~term~":"~typeName(c.type,env)~"))"; }
			string raw(string d){ return liftRaw(d,typeName(c.type,env)); }
			string element(){
				auto ty=cast(CallExp)args[1].type;
				enforce(ty && ty.isSquare,"expected a PSI Distribution type");
				return typeName(ty.arg,env);
			}
			string sampledBit(bool b){
				if(c.type is Bool()) return b?"δ(true)":"δ(false)";
				return ret(b?"1":"0");
			}
			string normalize(string d){ return "scaleD(1/massD("~d~"),"~d~")"; }
			switch(kind){
			case Token.flip,Token.samplePrecondition:
				return raw("addD(scaleD(1-"~arg(0)~","~sampledBit(kind!=Token.flip)~
					"),scaleD("~arg(0)~","~sampledBit(kind==Token.flip)~"))");
			case Token.array:{
				auto n=coerceValue(vs[0],args[1].type,ℕt(),env);
				if(auto a=cast(ArrayTy)c.type) return point(arrayInit(n,vs[1],typeName(a.next,env)));
				auto v=cast(VectorTy)c.type;
				enforce(v && v.isTupleTy,text("vector construction needs a known length at ",c.loc));
				string[] items;
				foreach(i;0..v.length) items~=vs[1];
				return point("("~tupleValue(items)~":"~typeName(v,env)~")");
			}
			case Token.exp,Token.log,Token.sin,Token.cos,Token.abs,Token.floor,Token.ceil:
				return raw(ret(text(kind)~arg(0)));
			case Token.inferPrecondition:
				return point("massD("~arg(0)~"(()))");
			case Token.infer:
				return point(normalize(arg(0)~"(())"));
			case Token.sample:
				if(vs.length==1) return arg(0);
				return raw("scaleD(1/(1-"~arg(1)~"),"~successPart(arg(0),element())~")");
			case Token.expectation:{
				auto x=fresh();
				auto d=successPart(arg(0),element());
				auto mean="massD(weightD(λ("~x~":ℝ)."~x~","~d~"))";
				return point(vs.length==2?"("~mean~"/(1-"~arg(1)~"))":mean);
			}
			case Token.errorPr:
				return point(errorMass(arg(0),element()));
			case Token.uniform,Token.gauss,Token.laplace,Token.exponential:{
				import qsymcontinuous : ContinuousLaw;
				auto law=ContinuousLaw(kind,arg(0),vs.length==2?arg(1):null);
				return raw(law.distribution(fresh()));
			}
			case Token.uniformInt,Token.uniformIntPrecondition:{
				auto i=fresh(),a=arg(0),b=arg(1);
				auto size="max(0,floor("~b~")-ceil("~a~")+1)";
				if(kind==Token.uniformIntPrecondition) return raw(ret(size));
				auto pointIndex="ceil("~a~")+("~i~":ℤ)";
				return raw("rangeD(floorN("~size~"),λ("~i~":ℕ).scaleD(1/"~size~","~ret(pointIndex)~"))");
			}
			case Token.geometric,Token.poisson,Token.binomial,Token.negBinomial:{
				auto i=fresh();
				string weight, size;
				if(kind==Token.geometric) weight=arg(0)~"*(1-"~arg(0)~")^"~i;
				else if(kind==Token.poisson){
					auto j=fresh();
					auto factorial="(prodN("~i~",λ("~j~":ℕ).1+"~j~"):ℝ)";
					weight="exp(-"~arg(0)~")*"~arg(0)~"^"~i~"/"~factorial;
				}
				else{
					auto n=arg(0), p=arg(1);
					if(kind==Token.binomial){
						size=n;
						weight="(choose(floorN("~n~"),"~i~"):ℝ)*"~p~"^"~i~
							"*(1-"~p~")^(floorN("~n~") sub "~i~")";
					}else{
						auto j=fresh();
						// Integer shapes count placements of the previous successes.
						// The rising product extends that coefficient to real shapes.
						auto shape="floorN("~n~")", offset="("~shape~" sub 1)";
						auto count="(choose("~i~"+"~offset~","~offset~"):ℝ)";
						auto rising="prodN("~i~",λ("~j~":ℕ).("~n~"+"~j~")/((1+"~j~"):ℝ))";
						auto coefficient="(if "~n~"="~shape~" then "~count~" else "~rising~")";
						weight=coefficient~"*"~p~"^"~n~"*(1-"~p~")^"~i;
					}
				}
				auto atom="scaleD("~weight~","~ret(i)~")";
				if(size) return raw("rangeD(floorN("~size~")+1,λ("~i~":ℕ)."~atom~")");
				return raw("sumD(λ("~i~":ℕ)."~atom~")");
			}
			case Token.categoricalPrecondition,Token.categorical:{
				auto i=fresh();
				auto a=arrayCoercion(arg(0),args[1].type,arrayTy(ℝ()),env);
				auto valid=i~"<"~arrayLength(a);
				auto p=arrayEntry(a,i);
				if(kind==Token.categoricalPrecondition){
					string sum(string term){ return "(∑("~i~":ℕ).(if "~valid~" then "~term~" else 0))"; }
					auto test=sum("["~p~"<0]")~"=0∧"~sum(p)~"=1";
					return point(c.type is Bool()?"("~test~")":"(["~test~"]:"~typeName(c.type,env)~")");
				}
				auto atom="scaleD("~p~","~ret(i)~")";
				return raw("rangeD("~arrayLength(a)~",λ("~i~":ℕ)."~atom~")");
			}
			default:
				// A literal whose body already uses qsym distribution syntax
				// is a first-class kernel. Bind its formal parameters before
				// applying the actuals, so no textual substitution can capture.
				import qsymjoint : kernelBody, jointKernel, legacyAliases, renameFixedPointFormals;
				renameFixedPointFormals(spec);
				auto body=kernelBody(spec);
				auto originals=legacyAliases(spec,body);
				string kernel;
				if(spec.results.length==1)
					kernel="(Λ("~spec.results[0]~":"~typeName(c.type,env)~")."~body~")";
				else{
					auto fields=c.type.isTupleTy;
					enforce(fields && fields.length==spec.results.length && fields.length>=2,
						text("joint sampleFrom needs a tuple type matching its output signature at ",c.loc));
					string[] types;
					foreach(i;0..fields.length) types~=typeName(fields[i],env);
					kernel=jointKernel(spec,types,typeName(c.type,env),body);
				}
				foreach_reverse(i,name;spec.parameters)
					kernel="(λ("~name~":"~typeName(args[i+1].type,env)~")."~kernel~")";
				// Check the kernel outside the PSI environment. Like sym, a free
				// scalar in the literal denotes an external real parameter.
				// Apply those parameters outside every source binder and formal.
				import qsym.functional : FunctionSyntax;
				import qsym.ir : Session;
				auto session=Session.open();
				FunctionSyntax syntax;
				syntax.inspectType(session.arena,kernel);
				if (syntax.scalar.variables.length) {
					import qsym.ir : Sort;
					import qsym.spec : Parser;
					import qsym.distribution_syntax : distributionOccurs;
					auto operand=Parser(body).parseRawExpression();
					foreach_reverse(v;syntax.scalar.variables) {
						enforce(v.sort==Sort.real_ && distributionOccurs(operand,v.name),
						        text("unresolved non-scalar literal parameter at ",c.loc));
						kernel="(λ("~v.name~":ℝ)."~kernel~")";
					}
					foreach(v;syntax.scalar.variables)
						kernel="("~kernel~")("~literalParameter(originals.get(v.name,v.name))~")";
				}
				foreach(v;vs) kernel="("~kernel~")("~v~")";
				return raw(kernel);
			}
		});
	}
}
