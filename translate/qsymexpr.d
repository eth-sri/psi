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
			if(cast(ArrayTy)to) return coerceValue(*array,vectorStorage(from),to,env);
			if(cast(VectorTy)to && !isEqual(from,to,null))
				return rememberVector(coerceValue(*array,vectorStorage(from),vectorStorage(to),env));
		}
		if(from is to || isEqual(from,to,null)) return v;
		if(cast(BottomTy)from){
			// An empty carrier has a unique partial map to every result type.
			return "(λ("~fresh()~":Empty).undefined("~typeName(to,env)~"))("~v~")";
		}
		auto fromD=cast(CallExp)from, toD=cast(CallExp)to;
		if(fromD && toD && isPreludeSymbol(cast(Identifier)fromD.e)=="Distribution" &&
				isPreludeSymbol(cast(Identifier)toD.e)=="Distribution")
			return sequence(v,typeName(fromD.arg,env),typeName(toD.arg,env),
				(x)=>point(coerceValue(x,fromD.arg,toD.arg,env)));
		if(auto array=cast(ArrayTy)to) return arrayCoercion(v,from,array,env);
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
			for(auto decl=id.meaning;decl;decl=decl.splitFrom)
				if(auto value=decl in env){
					enforce(*value !in templates,"first-class type abstraction requires a concrete instantiation");
					enforce(*value !in sizedVectors,text("runtime-sized vector needs a length, index or array context at ",id.loc));
					return *value;
				}
			if(id.meaning){
				auto src=id.meaning.canonicalSource;
				if(auto value=src in env){
					enforce(*value !in templates,"first-class type abstraction requires a concrete instantiation");
					enforce(*value !in sizedVectors,text("runtime-sized vector needs a length, index or array context at ",id.loc));
					return *value;
				}
			}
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

	string bindValue(Expression e,Env env,string delegate(string) k){
		if(auto v=trivial(e,env)){
			// A local bound directly to a literal has the same value as a
			// specialized parameter. Reassignment gives it a different key.
			size_t n;
			if(cast(LiteralExp)e && staticNatural(e,env,n)) naturalArguments[v]=n;
			return k(v);
		}
		if(thresholdDraws.length) if(auto call=cast(CallExp)observationOperand(e))
			if(auto law=call in thresholdDraws) return bindThreshold(*law,k);
		auto d=expr(e,env);
		// Refine the successful continuation only. The key is its fresh SSA
		// value, so reassignment cannot inherit a previous draw's support.
		IntegerBound bound;
		if((e.type is ℕt() || e.type is ℤt()) && integerSupport(e,env,bound)){
			if(e.type is ℕt() && bound.first<0) bound.first=0;
			if(bound.first>bound.last) return sequence(d,typeName(e.type,env),answerType,k);
			return sequence(d,typeName(e.type,env),answerType,(string v){
				drawBounds[v]=bound;
				scope(exit) drawBounds.remove(v);
				return k(v);
			});
		}
		return sequence(d,typeName(e.type,env),answerType,k);
	}

	// At an application boundary the expected domain can forget a vector's
	// dependent length. Construct a checked slice directly in that carrier.
	private string bindAs(Expression e,Expression wanted,Env env,string delegate(string) k){
		if(auto literal=literalArray(e,wanted,env,k)) return literal;
		if(auto resolved=sizedVectorAsArray(e,wanted,env,k)) return resolved;
		if(auto let=cast(LetExp)e) if(auto src=let.isForward(true)) return bindAs(src,wanted,env,k);
		if(auto slice=cast(SliceExp)e) if(cast(ArrayTy)wanted && !slice.type.isTupleTy){
			auto d=sliceKernel(slice,wanted,env);
			return sequence(d,typeName(wanted,env),answerType,k);
		}
		if(auto t=cast(TupleExp)e) if(!isEqual(e.type,wanted,null)){
			auto fields=tupleFields(wanted,env);
			if(fields && fields.length==t.e.length){
				string collect(size_t i,string[] values){
					if(i==fields.length) return k("("~tupleValue(values)~":"~typeName(wanted,env)~")");
					return bindAs(t.e[i],fields[i],env,(v)=>collect(i+1,values~v));
				}
				return collect(0,[]);
			}
		}
		return bindValue(e,env,(v)=>k(coerceValue(v,e.type,wanted,env)));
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
				else if(auto target=cast(ArrayTy)wanted){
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
		if(cast(ArrayTy)wanted && cast(VectorTy)e.type){
			auto previous=answerType;
			answerType=typeName(wanted,env);
			scope(exit) answerType=previous;
			if(auto literal=literalArray(e,wanted,env,(v)=>point(v))) return literal;
			if(auto result=sizedVectorAsArray(e,wanted,env,(v)=>point(v))) return result;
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
		return bindValue(e,env,(v)=>point(coerceValue(v,e.type,wanted,env)));
	}

	string expression(Expression e,Env env){ return expr(e,env); }

	string expr(Expression e, Env env){
		auto saved=answerType;
		answerType=typeName(e.type,env);
		scope(exit) answerType=saved;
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
			if(auto method=receiverMethod(c)){
				enforce(!changesReceiver(method),"direct receiver update requires a PSI state continuation");
				if(auto result=readOnlyCall(c,method,env)) return result;
			}
			// The PSI checker recognizes the one-argument zero-filled array on
			// a definition's RHS and gives the callee a type but no declaration.
			if(auto id=cast(Identifier)c.e) if(!id.meaning && id.name=="array" &&
					!c.isSquare && isSubtype(c.arg.type,ℕt()) && c.type==arrayTy(ℝ()))
				return bindValue(c.arg,env,(n)=>point(arrayInit(coerceValue(n,c.arg.type,ℕt(),env),"(0:ℝ)","ℝ")));
			if(auto poly=polynomialDerivative(c,env)) return poly;
			if(auto vector=vectorApplication(c,env)) return vector;
			if(auto vec=literalVector(c,env)) return vec;
			if(isBuiltInCall(c)==BuiltIn.readCSV) return csvKernel(c);
			if(auto value=appliedTemplate(c,env)) return value;
			if(auto value=callbackApplication(c,env)) return value;
			if(auto rec=rankedCall(c,env)) return rec;
			if(auto infer=inferenceCall(c,env)) return infer;
			if(auto query=queryExpression(c,env)) return query;
			if(isBuiltInCall(c)==BuiltIn.sampleFrom) return sampleExpr(c,env);
			if(auto d=observedFreshArgument(c,env)) return d;
			if(auto d=certifiedContinuousSampler(c,env)) return d;
			auto builtin=isPreludeCall(c);
			if(builtin=="uniformInt") if(auto d=finiteUniform(c,env)) return d;
			if(builtin=="categorical") if(auto d=finiteCategorical(c,env)) return d;
			if(builtin=="binomial") if(auto d=finiteBinomial(c,env)) return d;
			// The prelude flip range assertion is decidable before translating
			// its body when both numerator and denominator are integer literals.
			if(builtin=="flip" || builtin=="bernoulli"){
				auto weights=coinWeights(c.arg);
				if(weights.yes){
					auto raw="addD(scaleD(1-"~weights.yes~",δ(false)),scaleD("~weights.yes~",δ(true)))";
					return liftRaw(raw,"𝔹");
				}
			}
			if(!structural && !builtin) if(auto d=finiteTailCall(c,env)) return d;
			if(!builtin) if(auto d=bitwiseCall(c,env)) return d;
			auto ft=cast(FunTy)c.e.type;
			enforce(ft !is null,text("qsym cannot apply ",c.e," at ",c.loc));
			auto chart=inferredSource(c.arg,env);
			if(chart.function_ && chart.function_.ret.isTupleTy)
				if(auto f=specializedFunction(c.e,env,chart))
					return bindAs(c.arg,ft.dom,env,(a)=>"("~f~")("~a~")");
			return bindValue(c.e,env,(f)=>bindAs(c.arg,ft.dom,env,(a)=>"("~f~")("~a~")"));
		}
		// Constant folding can turn a vector into a TupleExp whose fields
		// retain narrower literal types, e.g. 𝔹 for the first 1 in [1,2].
		// Both literal forms must convert to the checked element type.
		string literalProduct(Expression[] fields){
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
			if(auto result=sizedVector(i.e,env,(string v,Env after)=>bindValue(i.a,after,(string n)=>
				checkedArrayIndex(v,n,i.a.type,after,answerType,(j)=>point(arrayEntry(v,j)))))) return result;
			return bindValue(i.e,env,(v)=>bindValue(i.a,env,(n){
				if(cast(ArrayTy)i.e.type){
					if(boundsFollowFromLoop(i,env)){
						auto index=isSubtype(i.a.type,ℕt())?n:"floorN("~n~")";
						return point(arrayEntry(v,index));
					}
					return checkedArrayIndex(v,n,i.a.type,env,typeName(i.type,env),(j)=>point(arrayEntry(v,j)));
				}
				auto natural=isSubtype(i.a.type,ℕt());
				auto index=natural?coerceValue(n,i.a.type,ℕt(),env):"floorN("~n~")";
				auto fields=tupleFields(i.e.type,env);
				if(fields){
					if(auto idx=i.a.asIntegerConstant(true)){
						if(idx.get()<0 || idx.get()>=fields.length) return boundsFailure(typeName(i.type,env));
						auto j=idx.get().to!size_t;
						return point(coerceValue(text("get(",v,",",j,")"),fields[j],i.type,env));
					}
					if(cast(TupleTy)i.e.type){
						auto value=boundsFailure(typeName(i.type,env));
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
				return guardBounds(ok,value,typeName(i.type,env));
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
			return bindValue(b.e1,env,(x){
				if(cast(AndThenExp)b) return "(if "~x~" then "~expr(b.e2,env)~" else "~point("false")~")";
				if(cast(OrElseExp)b) return "(if "~x~" then "~point("true")~" else "~expr(b.e2,env)~")";
				return bindValue(b.e2,env,(y)=>binaryExpr(b,x,y,env));
			});
		}
		throw new Exception(text("unsupported qsym expression ",e.kind," at ",e.loc));
	}

	// Specialize direct integer helpers at their actual operands. Only use
	// this for nonrecursive bodies and keep the ordinary call-by-value bind
	// even when the resulting kernel does not mention all its arguments.
	private string bitwiseCall(CallExp call,Env env){
		auto id=cast(Identifier)call.e;
		if(!id || !id.meaning || call.isSquare || call.arg in methodOperands) return null;
		auto fd=cast(FunctionDef)id.meaning.canonicalSource;
		if(!fd || fd in env || !fd.body_ || fd.isSquare || fd.context || fd.isConstructor ||
				fd.capturedDecls.length || !fd.params.length) return null;
		auto tuple=cast(TupleExp)call.arg;
		if(fd.isTuple && !tuple) return null;
		auto args=fd.isTuple ? tuple.e : [call.arg];
		if(args.length!=fd.params.length) return null;
		bool bits;
		if(containsInScope(fd.body_,(Expression e){
			if(cast(BitAndExp)e || cast(BitOrExp)e || cast(BitXorExp)e ||
					cast(BitAndAssignExp)e || cast(BitOrAssignExp)e || cast(BitXorAssignExp)e) bits=true;
			return !!cast(CallExp)e;
		}) || !bits) return null;
		IntegerBound[] inputs;
		foreach(i,p;fd.params){
			if(p.vtype !is ℕt() && p.vtype !is ℤt()) return null;
			IntegerBound n;
			if(!integerSupport(args[i],env,n) || n.first!=n.last) return null;
			inputs~=n;
		}
		auto fn=functionValue(fd,env,false,false,GenericClosure.init,inputs);
		return bindAs(call.arg,fd.ftype.dom,env,(v)=>"("~fn~")("~v~")");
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
			if(b.e1.type is unit) return point(r);
			if(b.e2.type is unit) return point(l);
			if(auto target=cast(ArrayTy)b.type){
				if(emptyArray(b.e1)) return point(coerceValue(r,b.e2.type,target,env));
				if(emptyArray(b.e2)) return point(coerceValue(l,b.e1.type,target,env));
				return point(arrayConcat(arrayCoercion(l,b.e1.type,target,env),
					arrayCoercion(r,b.e2.type,target,env),typeName(target.next,env)));
			}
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
		if(structural && bits && cmp=="=") return point("eqB("~l~","~r~")");
		if(cmp && (!isNumericTy(b.e1.type) || (b.e1.type is Bool() && b.e2.type is Bool() && (cmp=="="||cmp=="≠"))))
			return point("("~l~cmp~r~")");

		string number(string v,Expression t){
			return t is Bool()?coerceValue(v,t,ℕt(),env):v;
		}
		auto x=number(l,b.e1.type), y=number(r,b.e2.type);
		if(cmp){
			if(auto known=arraySizeComparison(b.e1,b.e2,cmp,env)) return point(known);
			return point("("~x~cmp~y~")");
		}
		if(cast(BitAndExp)b || cast(BitOrExp)b || cast(BitXorExp)b){
			auto op=cast(BitAndExp)b?"∧":cast(BitOrExp)b?"∨":"≠";
			IntegerBound fixed;
			if(integerSupport(b,env,fixed) && fixed.first==fixed.last){
				if(b.type is Bool()) return point(fixed.first==0?"false":"true");
				return point(text("(",fixed.first,":",typeName(b.type,env),")"));
			}
			auto value=bitwiseValue(op,x,y);
			if(b.type is Bool()) value="("~value~"≠0)";
			if(b.type is ℕt()) value="floorN("~value~")";
			return point(value);
		}
		string op;
		if(cast(AddExp)b) op="+";
		if(cast(SubExp)b) op="-";
		if(cast(MulExp)b) op="*";
		if(cast(DivExp)b) op="/";
		if(cast(PowExp)b) op="^";
		string result;
		// An Iverson bracket in qsym's surface product guards the entire
		// product. PSI evaluates both operands before multiplying, even
		// when one is a Boolean. Use strict multiplication in this case.
		if(structural && (op=="*" || op=="/") && (b.e1.type is Bool() || b.e2.type is Bool())
				&& isNumericTy(b.type)<=NumericType.ℝ){
			auto target=b.type is Bool()?ℕt():b.type;
			auto kind=["","","N","Z","Q","R"][isNumericTy(target)];
			auto lhs=coerceValue(x,b.e1.type is Bool()?ℕt():b.e1.type,target,env);
			auto rhs=coerceValue(y,b.e2.type is Bool()?ℕt():b.e2.type,target,env);
			if(op=="/") rhs="inv"~kind~"("~rhs~")";
			result="mul"~kind~"("~lhs~","~rhs~")";
		}else if(op) result="("~x~op~y~")";
		else if(cast(IDivExp)b){
			result=(isSubtype(b.type,ℕt())?"floorN(":"floor(")~x~"/"~y~")";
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
			if(!isSubtype(b.e2.type,ℕt()) && !isPositive(b.e1,true))
				valid="("~x~"≠0∨0≤"~y~")∧(0≤"~x~"∨inZ("~y~"))";
		}
		if(valid) return "(if "~valid~" then "~success~" else "~fault(typeName(b.type,env))~")";
		return success;
	}

	// Keep a compact sum for large or symbolic supports. For a small concrete
	// support, expose the atoms directly to the bind and projection rules.
	private enum maxFiniteAtoms=32;

	private static string addAtoms(string[] atoms){
		assert(atoms.length);
		if(atoms.length==1) return atoms[0];
		auto middle=atoms.length/2;
		return "addD("~addAtoms(atoms[0..middle])~","~addAtoms(atoms[middle..$])~")";
	}

	private struct IntegerBound {
		import qsym.number : BigInt;
		BigInt first, last;
		Expression operand;
	}

	private IntegerBound[string] drawBounds;

	private enum Rounding { exact, down, up }

	private bool integerBound(Expression e,Env env,bool lower,out IntegerBound bound){
		return integerSupport(e,env,bound,lower?Rounding.up:Rounding.down);
	}

	// Bound integer-valued operands before expanding a finite sampler. A
	// nonconstant operand must still be evaluated, even for a singleton
	// range: it can fail, and different uses must see the same draw.
	private bool integerSupport(Expression e, Env env, out IntegerBound bound, Rounding rounding=Rounding.exact){
		import qsym.number : BigInt;
		e=observationOperand(e);
		if(auto id=cast(Identifier)e) if(auto support=splitValue(id.meaning,env) in drawBounds){
			bound=IntegerBound(support.first,support.last,e);
			return true;
		}
		size_t n;
		if(staticNatural(e,env,n)){
			bound=IntegerBound(BigInt(n),BigInt(n));
			return true;
		}
		if(cast(BitAndExp)e || cast(BitOrExp)e || cast(BitXorExp)e){
			auto b=cast(ABinaryExp)e;
			IntegerBound x,y;
			if(b.e1 !in methodOperands && b.e2 !in methodOperands &&
					integerSupport(b.e1,env,x) && x.first==x.last &&
					integerSupport(b.e2,env,y) && y.first==y.last){
				auto value=cast(BitAndExp)b ? x.first & y.first :
					cast(BitOrExp)b ? x.first | y.first : x.first ^ y.first;
				bound=IntegerBound(value,value,e);
				return true;
			}
		}
		if(e.type is Bool()){
			bound=IntegerBound(BigInt(0),BigInt(1),e);
			return true;
		}
		if(auto c=cast(CallExp)e){
			auto name=isPreludeCall(c);
			auto args=cast(TupleExp)observationOperand(c.arg);
			IntegerBound l,r;
			if(name=="uniformInt" && args && args.e.length==2 &&
					integerBound(args.e[0],env,true,l) && integerBound(args.e[1],env,false,r) && l.first<=r.last)
				bound=IntegerBound(l.first,r.last,e);
			else if(name=="binomial" && args && args.e.length==2 && integerSupport(args.e[0],env,l) && l.last>=0)
				bound=IntegerBound(BigInt(0),l.last,e);
			else if(name=="categorical"){
				auto fields=tupleFields(c.arg.type,env);
				if(!fields || !fields.length) return false;
				bound=IntegerBound(BigInt(0),BigInt(fields.length-1),e);
			}else return false;
			return true;
		}
		IntegerBound l,r;
		if(auto a=cast(TypeAnnotationExp)e) if(integerSupport(a.e,env,l)){
			// Keep the conversion itself: narrowing may reject a branch.
			bound=IntegerBound(l.first,l.last,e);
			return true;
		}
		if(auto u=cast(UMinusExp)e) if(integerSupport(u.e,env,l)){
			bound=IntegerBound(-l.last,-l.first,l.operand?e:null);
			return true;
		}
		auto b=cast(ABinaryExp)e;
		if(b && (cast(SubExp)b || cast(AddExp)b) && integerSupport(b.e1,env,l) && integerSupport(b.e2,env,r)){
			auto operand=l.operand || r.operand ? e : null;
			bound=cast(SubExp)b ? IntegerBound(l.first-r.last,l.last-r.first,operand)
				: IntegerBound(l.first+r.first,l.last+r.last,operand);
			return true;
		}
		BigInt value;
		auto f=cast(FieldExp)e;
		ArraySizes sizes;
		if(f && !f.f.meaning && f.f.name=="length" && cast(Identifier)f.e &&
				cast(ArrayTy)f.e.type && arraySizeRange(f.e,env,sizes)){
			bound=IntegerBound(BigInt(sizes.first),BigInt(sizes.last),e);
			return true;
		}
		if(f && !f.f.meaning && f.f.name=="length" && cast(Identifier)f.e &&
				splitValue((cast(Identifier)f.e).meaning,env) && f.e.type.isTupleTy)
			value=f.e.type.isTupleTy.length;
		else{
			auto scalar=observedScalar(e,env);
			if(!scalar.constant) return false;
			auto q=scalar.value;
			value=q.numerator/q.denominator;
			if(!q.integral){
				if(rounding==Rounding.exact) return false;
				if(rounding==Rounding.up && q.numerator>0) ++value;
				if(rounding==Rounding.down && q.numerator<0) --value;
			}
		}
		bound=IntegerBound(value,value);
		return true;
	}

	private string withIntegerBound(IntegerBound bound,Env env,string delegate(string) k){
		if(!bound.operand) return k(text(bound.first));
		return bindValue(bound.operand,env,(v)=>k(bound.operand.type is Bool()?"["~v~"]":v));
	}

	private string finiteUniform(CallExp call, Env env){
		import astopt : noCheck;
		auto args=cast(TupleExp)observationOperand(call.arg);
		if(!args || args.e.length!=2) return null;
		IntegerBound lo, hi;
		if(!integerBound(args.e[0],env,true,lo) || !integerBound(args.e[1],env,false,hi)) return null;
		// An assertion guards the normalizing denominator on paths where the
		// conditional range might be empty. Keep the unchecked sampler intact
		// if no such assertion is available.
		auto mayBeEmpty=lo.last>hi.first;
		if(lo.first>hi.last || hi.last-lo.first>=maxFiniteAtoms || (mayBeEmpty && noCheck)) return null;
		return withIntegerBound(lo,env,(l)=>withIntegerBound(hi,env,(h){
			string[] atoms;
			for(auto i=lo.first; i<=hi.last; ++i){
				auto atom=text("δ((",i,":ℤ))");
				if(i<lo.last) atom=text("(if ",l,"≤",i," then ",atom," else zeroD(ℤ))");
				if(i>hi.first) atom=text("(if ",i,"≤",h," then ",atom," else zeroD(ℤ))");
				atoms~=atom;
			}
			auto size=lo.operand || hi.operand ? text("(",h,"-(",l,")+1)") : text(atoms.length);
			auto d=liftRaw(atoms.length==1?atoms[0]:text("scaleD(1/",size,",",addAtoms(atoms),")"),"ℤ");
			if(mayBeEmpty) d=text("(if ",l,"≤",h," then ",d," else ",fault("ℤ"),")");
			return d;
		}));
	}

	private string finiteCategorical(CallExp call, Env env){
		import astopt : noCheck;
		auto fields=tupleFields(call.arg.type,env);
		if(!fields || !fields.length || fields.length>maxFiniteAtoms) return null;
		// Bind the entire vector before projecting its entries. In particular
		// checking that the probabilities sum to one must not resample them.
		return bindValue(call.arg,env,(v){
			string[] weights, checks, atoms;
			foreach(i;0..fields.length){
				auto p=coerceValue(text("get(",v,",",i,")"),fields[i],ℝ(),env);
				weights~=p;
				checks~="0≤"~p;
				atoms~=text("scaleD(",p,",δ((",i,":ℕ)))");
			}
			auto d=liftRaw(addAtoms(atoms),"ℕ");
			if(noCheck) return d;
			checks~=weights.join("+")~"=1";
			return "(if "~checks.join("∧")~" then "~d~" else "~fault("ℕ")~")";
		});
	}

	private string finiteBinomial(CallExp call, Env env){
		import astopt : noCheck;
		import qsym.number : BigInt, Rational;
		auto args=cast(TupleExp)observationOperand(call.arg);
		if(!args || args.e.length!=2) return null;
		IntegerBound support;
		if(!integerSupport(args.e[0],env,support) || support.last<0 ||
			support.last>=maxFiniteAtoms || (support.first<0 && noCheck)) return null;
		auto chance=observedScalar(args.e[1],env);
		auto valid=chance.constant && chance.nonnegative && chance.value<=Rational(1);
		string row(long n,string p){
			string[] atoms;
			// C(n,k+1) = C(n,k)*(n-k)/(k+1). Only include nonzero
			// exponents, so p=0 and p=1 do not require evaluating 0^0.
			auto choose=BigInt(1);
			foreach(k;0..n+1){
				auto weight=text(choose);
				if(k) weight~=text("*(",p,")^",k);
				if(k<n) weight~=text("*(1-(",p,"))^",n-k);
				atoms~=text("scaleD(",weight,",δ((",k,":ℕ)))");
				choose=choose*(n-k)/(k+1);
			}
			return addAtoms(atoms);
		}
		string sample(string n,string p){
			// Select the row by its already evaluated count. Balanced tests
			// keep nesting logarithmic even at the finite support limit.
			string choose(long lo,long hi){
				if(lo==hi) return row(lo,p);
				auto m=(lo+hi)/2;
				return text("(if ",n,"≤",m," then ",choose(lo,m)," else ",choose(m+1,hi),")");
			}
			auto d=liftRaw(choose(support.first<0?0:support.first.toLong(),support.last.toLong()),"ℕ");
			if(support.first<0) d=text("(if 0≤",n," then ",d," else ",fault("ℕ"),")");
			if(noCheck || valid) return d;
			return "(if 0≤"~p~"∧"~p~"≤1 then "~d~" else "~fault("ℕ")~")";
		}
		return withIntegerBound(support,env,(n){
			if(valid) return sample(n,"("~chance.value.toString~":ℝ)");
			return bindAs(args.e[1],ℝ(),env,(p)=>sample(n,p));
		});
	}

    private struct CoinWeights {
        import qsym.number : Rational;
        string no, yes;
        bool interior;
        Rational chance;
    }

    private CoinWeights coinWeights(Expression e) {
        import qsym.number : Rational;
        if (auto a=cast(TypeAnnotationExp)e) return coinWeights(a.e);
        if (auto d=cast(DivExp)e) {
            auto n=d.e1.asIntegerConstant(), den=d.e2.asIntegerConstant();
            if (n && den && den.get()>0 && n.get()>=0 && n.get()<=den.get()) {
                auto p=n.get(), total=den.get();
                return CoinWeights(text("(",total-p,"/",total,":ℝ)"),
                    text("(",p,"/",total,":ℝ)"),p>0 && p<total,Rational(p,total));
            }
        }
        if (auto n=e.asIntegerConstant()) {
            if (n.get()==0) return CoinWeights("(1:ℝ)","(0:ℝ)");
            if (n.get()==1) return CoinWeights("(0:ℝ)","(1:ℝ)",false,Rational(1));
        }
        return CoinWeights.init;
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
		if(kind==Token.none && isIndexedAtom(spec)) {
			string lower(size_t i,Expression[] types,string[] values){
				if(i==args.length) return indexedAtom(spec,types,values,c.type,env);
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
				return raw("scaleD(1/"~size~",sumD(λ("~i~":ℤ).scaleD(["~a~"≤"~i~"∧"~i~"≤"~b~"],"~ret(i)~")))");
			}
			case Token.geometric,Token.poisson,Token.binomial,Token.negBinomial:{
				auto i=fresh();
				string weight, size;
				if(kind==Token.geometric) weight=arg(0)~"*(1-"~arg(0)~")^"~i;
				else if(kind==Token.poisson) weight="exp(-"~arg(0)~")*"~arg(0)~"^"~i~"/tgamma(1+"~i~")";
				else{
					auto n=arg(0), p=arg(1);
					if(kind==Token.binomial){
						size=n;
						weight="tgamma(1+"~n~")/(tgamma(1+"~i~")*tgamma(1+"~n~"-"~i~"))*"~
							p~"^"~i~"*(1-"~p~")^(floorN("~n~") sub "~i~")";
					}else weight="tgamma("~n~"+"~i~")/(tgamma("~n~")*tgamma(1+"~i~"))*"~p~"^"~n~"*(1-"~p~")^"~i;
				}
				auto atom="scaleD("~weight~","~ret(i)~")";
				if(size) atom="(if "~i~"≤"~size~" then "~atom~" else zeroD("~typeName(c.type,env)~"))";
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
				return raw("sumD(λ("~i~":ℕ).(if "~valid~" then "~atom~" else zeroD("~typeName(c.type,env)~")))");
			}
			default:
				// A literal whose body already uses qsym distribution syntax
				// is a first-class kernel. Bind its formal parameters before
				// applying the actuals, so no textual substitution can capture.
				import qsymjoint : kernelBody, jointKernel, legacyAliases, renameFixedPointFormals, translatedDirac;
				renameFixedPointFormals(spec);
				auto body=kernelBody(spec);
				auto originals=legacyAliases(spec,body);
				if(spec.results.length==1 && c.type is ℝ()) body=translatedDirac(body,spec.results[0]);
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
