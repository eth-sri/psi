// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymobserve;

mixin template QObserve(){
	import ast.expression, ast.declaration, ast.type;
	import ast.semantic_ : isPreludeCall;
	import qsym.number : Rational, BigInt;
	import qsymcontinuous : ContinuousLaw;
	import samplefrom : Token;
	import std.conv : text;

	private static Expression unscopedStatement(Expression e){
		while(auto b=cast(CompoundExp)e){
			if(b.blscope_ || !b.s.length) break;
			foreach(tail;b.s[1..$]){
				auto discard=cast(ForgetExp)tail;
				if(!discard || discard.val) return e;
			}
			e=b.s[0];
		}
		return e;
	}

	private static Expression observationOperand(Expression e){
		while(auto le=cast(LetExp)e){
			if(auto forwarded=le.isForward(true)){ e=forwarded; continue; }
			if(le.s.blscope_) break;
			foreach(stmt;le.s.s){
				auto discard=cast(ForgetExp)stmt;
				if(!discard || discard.val) return e;
			}
			e=le.e;
		}
		return e;
	}

	// Only total, effect-free real expressions may enter a graph map. Keep
	// exact rational literals for checking the prelude sampler domains.
	private struct Scalar {
		string term;
		bool constant;
		Rational value;
	}

	private static Scalar literalScalar(Rational value){
		return Scalar(text("(",value,":ℝ)"),true,value);
	}

	private Scalar observedScalar(Expression e, Env env){
		e=observationOperand(e);
		if(auto a=cast(TypeAnnotationExp)e){
			if(!isSubtype(a.e.type,a.type)) return Scalar.init;
			return observedScalar(a.e,env);
		}
		if(auto l=cast(LiteralExp)e){
			if(auto n=l.asIntegerConstant())
				return literalScalar(Rational(n.get(),BigInt(1)));
			if(auto q=l.asRationalConstant()){
				auto parts=q.get();
				auto exponent=parts[3];
				if(exponent < -4096 || exponent > 4096) return Scalar.init;
				auto n=parts[0], d=parts[1];
				auto factor=BigInt(parts[2])^^(exponent<0?-exponent:exponent);
				if(exponent<0) d*=factor; else n*=factor;
				return literalScalar(Rational(n,d));
			}
		}
		auto ty=isNumericTy(e.type);
		if(!ty || ty>NumericType.ℝ) return Scalar.init;
		if(cast(Identifier)e){
			if(auto v=trivial(e,env)) return Scalar(coerceValue(v,e.type,ℝ(),env));
			return Scalar.init;
		}
		if(auto u=cast(UMinusExp)e){
			auto a=observedScalar(u.e,env);
			if(!a.term) return Scalar.init;
			return a.constant?literalScalar(-a.value):Scalar("(-"~a.term~")");
		}
		auto b=cast(ABinaryExp)e;
		if(!b) return Scalar.init;
		auto l=observedScalar(b.e1,env), r=observedScalar(b.e2,env);
		if(!l.term || !r.term) return Scalar.init;
		auto literal=l.constant && r.constant;
		if(cast(AddExp)b)
			return literal?literalScalar(l.value+r.value):Scalar("("~l.term~"+"~r.term~")");
		if(cast(SubExp)b)
			return literal?literalScalar(l.value-r.value):Scalar("("~l.term~"-"~r.term~")");
		if(cast(MulExp)b)
			return literal?literalScalar(l.value*r.value):Scalar("("~l.term~"*"~r.term~")");
		if(cast(DivExp)b && r.constant && !r.value.zero)
			return literal?literalScalar(l.value/r.value):Scalar("("~l.term~"/"~r.term~")");
		if(cast(PowExp)b && r.constant && r.value.integral && r.value>Rational(0))
			return Scalar(text("(",l.term,"^(",r.value,"))"));
		return Scalar.init;
	}

	// A nonsingular primitive has the same density in a sample, a direct
	// score and a graph fibre. Leave any unresolved prelude checks and atoms
	// in the original expression when translating a general distribution.
	private ContinuousLaw primitiveLaw(Expression e,Env env,bool allowAtom=false){
		auto c=cast(CallExp)observationOperand(e);
		if(!c) return ContinuousLaw.init;
		Token kind;
		switch(isPreludeCall(c)){
		case "uniform": kind=Token.uniform; break;
		case "gauss": kind=Token.gauss; break;
		case "laplace": kind=Token.laplace; break;
		case "exponential": kind=Token.exponential; break;
		default: return ContinuousLaw.init;
		}
		auto tuple=cast(TupleExp)c.arg;
		auto args=tuple?tuple.e:[c.arg];
		if(args.length!=(kind==Token.exponential?1:2)) return ContinuousLaw.init;
		auto a=observedScalar(args[0],env);
		if(!a.term) return ContinuousLaw.init;
		if(kind==Token.exponential){
			if(!a.constant || a.value<=Rational(0)) return ContinuousLaw.init;
			return ContinuousLaw(kind,"("~a.term~")");
		}
		auto b=observedScalar(args[1],env);
		if(!b.constant) return ContinuousLaw.init;
		if(kind==Token.uniform && !a.constant) return ContinuousLaw.init;
		auto lower=kind==Token.uniform?a.value:Rational(0);
		if(b.value<lower || (!allowAtom && b.value==lower)) return ContinuousLaw.init;
		return ContinuousLaw(kind,"("~a.term~")","("~b.term~")");
	}

	private string certifiedContinuousSampler(CallExp c,Env env){
		auto law=primitiveLaw(c,env,true);
		if(law.kind==Token.none) return null;
		return liftRaw(law.distribution(fresh()),"ℝ");
	}

	// A stored scalar alone has no fresh distribution to score. In particular
	// do not treat a failed translation of a joint as an observation of a Dirac.
	private bool freshExpression(Expression e){
		return e.type is ℝ() && !hasReceiverCall(e) &&
			!containsInScope(e,(a)=>!!cast(AAssignExp)a || isScopeQuery(a)) &&
			containsInScope(e,(a)=>!!cast(CallExp)a && !a.isDeterministic());
	}

	private string scoreAt(Expression draw,string y,Env env,string continuation){
		auto law=primitiveLaw(draw,env);
		if(law.kind!=Token.none){
			auto w=law.weight(y), active=law.support(y);
			if(active!="true") w="["~active~"]*"~w;
			return "scaleD("~w~","~continuation~")";
		}

		// Evaluate the expression once. Only successes contribute to the
		// density. A failed assertion reaches the caller with its own mass.
		auto source=exprAs(draw,ℝ(),env);
		auto d=tagged?fresh():source;
		auto score="densityAtD("~successPart(d,"ℝ")~","~y~")";
		auto result="scaleD("~score~","~continuation~")";
		if(!tagged) return result;
		auto errors="scaleD("~errorMass(d,"ℝ")~","~fault(answerType)~")";
		return "(λ("~d~":"~kernelType("ℝ")~").addD("~errors~","~result~"))("~source~")";
	}

	private string directObservation(CObserveExp o,Env env,Fallthrough next){
		// Evaluate the left operand before a fresh right-hand draw. This also
		// handles two draws and preserves effects of the left operand.
		if(freshExpression(o.val)){
			auto t=observedScalar(o.var,env);
			if(t.term) return scoreAt(o.val,t.term,env,next(env));
			return stateValue(o.var,env,(string v,Env after)=>
				scoreAt(o.val,coerceValue(v,o.var.type,ℝ(),after),after,next(after)));
		}
		if(!freshExpression(o.var)) return null;
		auto t=observedScalar(o.val,env);
		return t.term?scoreAt(o.var,t.term,env,next(env)):null;
	}

	private static bool refersTo(Expression e,Declaration d){
		foreach(id;e.freeIdentifiers)
			if(id.meaning && id.meaning.canonicalSource is d.canonicalSource) return true;
		return false;
	}

	private string observedAssignment(Expression binding,CObserveExp o,Env env,Fallthrough next){
		auto def=cast(DefineExp)binding;
		auto id=def?cast(Identifier)def.e1:null;
		if(!id || id.type !is ℝ() || !freshExpression(def.e2)) return null;
		auto dest=destination(id,def.replacements);
		Expression operand=o.var, target=o.val;
		if(!refersTo(operand,dest)){
			if(!refersTo(target,dest)) return null;
			operand=o.val;
			target=o.var;
		}
		string resume(string z){ return bindPattern(def.e1,z,ℝ(),def.replacements,env,next); }
		auto x=fresh();
		auto local=env.dup;
		local[dest]=x;
		auto l=observedScalar(operand,local), r=observedScalar(target,local);
		if(!l.term || !r.term) return null;
		auto map=l.term, at=r.term;
		if(refersTo(target,dest)){
			map="("~map~"-"~at~")";
			at="(0:ℝ)";
		}else if(cast(Identifier)observationOperand(operand))
			return scoreAt(def.e2,at,env,resume(at));

		// Keep the original map and its support. qsym determines the
		// preimages, regularity conditions and weights of this fibre.
		auto law=primitiveLaw(def.e2,env);
		if(law.kind==Token.none) return null;
		auto mask="λ("~x~":ℝ).("~law.support(x)~")";
		auto fibre="(maskedGraphD("~mask~",λ("~x~":ℝ)."~map~"))("~at~")";
		auto kernel="weightD(λ("~x~":ℝ)."~law.weight(x)~","~fibre~")";
		return "bindD("~kernel~",λ("~x~":ℝ)."~resume(x)~")";
	}

	// A named, pure map is a let-binding. Rebuild it from the bound
	// coordinate in the continuation so both source names stay in scope.
	private string observedMapping(Expression binding,DefineExp mapping,Expression site,Env env,
			Fallthrough next){
		auto o=cast(CObserveExp)site;
		auto id=cast(Identifier)mapping.e1;
		if(!o || !id || id.type !is ℝ()) return null;
		auto dest=destination(id,mapping.replacements);
		foreach(reverse;[false,true]){
			auto use=cast(Identifier)observationOperand(reverse?o.val:o.var);
			if(!use || !refersTo(use,dest)) continue;
			auto target=reverse?o.var:o.val;
			if(refersTo(target,dest)) return null;
			return observedAssignment(binding,new CObserveExp(mapping.e2,target),env,(Env after)=>
				bindPattern(mapping.e1,observedScalar(mapping.e2,after).term,ℝ(),mapping.replacements,after,next));
		}
		return null;
	}
}
