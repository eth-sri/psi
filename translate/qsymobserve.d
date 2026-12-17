// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymobserve;

import ast.expression : Expression, CallExp;
import ast.declaration : FunctionDef;

// If the later binding itself names a continuous primitive, its ordinary
// observation rule already has both operands in scope. Preserve that
// coordinate even when an earlier binding also contained random calls.
bool continuousSite(Expression e){
	import ast.expression : CallExp;
	import ast.semantic_ : isPreludeCall;
	if(auto c=cast(CallExp)e) switch(isPreludeCall(c)){
		case "uniform": case "gauss": case "laplace": case "exponential": return true;
		default: break;
	}
	return false;
}

// A call may pass its fresh argument directly to the first observation
// in the callee. Preserve the argument as a coordinate until this use.
// The remaining statements are evaluated in the callee's scope.
FunctionDef observingFunction(CallExp call,out Expression target){
	import ast.expression;
	import ast.declaration;
	import ast.type : ℝ, freeIdentifiers;
	if(!call || call.isSquare || call.argumentsFirst || call.arg.type !is ℝ()) return null;
	auto f=cast(Identifier)call.e;
	auto fd=f && f.meaning?cast(FunctionDef)f.meaning.canonicalSource:null;
	if(!fd || !fd.body_ || !fd.body_.s.length || fd.isSquare || fd.isTuple ||
			fd.params.length!=1 || fd.ftype.dom !is ℝ()) return null;
	auto first=fd.body_.s[0];
	while(auto b=cast(CompoundExp)first){
		if(b.blscope_ || !b.s.length) return null;
		foreach(e;b.s[1..$]){
			auto drop=cast(ForgetExp)e;
			if(!drop || drop.val) return null;
		}
		first=b.s[0];
	}
	auto o=cast(CObserveExp)first;
	if(!o) return null;
	foreach(reverse;[false,true]){
		auto id=reverse?cast(Identifier)o.val:cast(Identifier)o.var;
		if(!id || !id.meaning || id.meaning.canonicalSource !is fd.params[0].canonicalSource) continue;
		target=reverse?o.var:o.val;
		foreach(v;target.freeIdentifiers)
			if(v.meaning && v.meaning.canonicalSource is fd.params[0].canonicalSource) return null;
		return fd;
	}
	return null;
}

mixin template QObserve(){
	import qsymobserve : continuousSite, observingFunction;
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

	private bool[FunctionDef] observing;
	private string observedCall(CallExp call,Env env,DefineExp binding=null,
			DefineExp store=null,Fallthrough next=null){
		Expression target;
		auto fd=observingFunction(call,target);
		if(!fd || fd in observing || fd in env || hasScopeQuery(fd)) return null;
		auto draw=call.arg;
		if(binding){
			auto lhs=cast(Identifier)binding.e1;
			auto arg=cast(Identifier)observationOperand(draw);
			if(!lhs || !arg || !refersTo(arg,destination(lhs,binding.replacements))) return null;
			draw=binding.e2;
		}
		if(!freshExpression(draw)) return null;
		auto y=observedScalar(target,env);
		if(!y.term) return null;
		observing[fd]=true;
		scope(exit) observing.remove(fd);
		auto saved=answerType;
		answerType=typeName(fd.ret,env);
		scope(exit) answerType=saved;
		auto inner=env.dup;
		inner[fd.params[0]]=y.term;
		auto body=functionBody(fd,inner,1);
		auto result=scoreAt(draw,y.term,env,body);
		if(!store) return result;
		answerType=saved;
		return sequence(result,typeName(fd.ret,env),answerType,(v)=>
			bindPattern(binding.e1,y.term,ℝ(),binding,env,(Env after)=>
				bindPattern(store.e1,v,fd.ret,store,after,next)));
	}

	// A second computation, independent of the observed coordinate, may
	// fail or reject before the score is applied. Its faults see the entire
	// success mass of the first draw. Only successful pairs see a density.
	private string observedPair(DefineExp binding,Expression target,Env env,
			Fallthrough next,DefineExp named=null){
		if(!isNumericTy(target.type) || isNumericTy(target.type)>NumericType.ℝ ||
				hasReceiverCall(target) || containsInScope(target,(e)=>!!cast(AAssignExp)e || isScopeQuery(e)))
			return null;
		auto source=exprAs(binding.e2,ℝ(),env);
		auto other=expr(target,env);
		auto ty=typeName(target.type,env);
		auto y=fresh();
		auto x=coerceValue(y,target.type,ℝ(),env);
		string resume(Env after){
			return named?bindPattern(named.e1,y,target.type,named,after,next):next(after);
		}
		// Keep the source assignment strict when widening the target.
		// Its conversion may be opaque even on a defined operand.
		auto z=target.type is ℝ()?x:fresh();
		auto body=bindPattern(binding.e1,z,ℝ(),binding,env,&resume);
		if(z!=x) body="(λ("~z~":ℝ)."~body~")("~x~")";
		auto d=tagged?fresh():source;
		auto successes=successPart(d,"ℝ");
		auto score="scaleD(densityAtD("~successes~","~x~"),"~body~")";
		auto branch="λ("~y~":"~ty~")."~score;
		if(!tagged) return "bindD("~other~","~branch~")";
		auto m=fresh();
		auto error=fault(answerType);
		auto second="bindD("~other~",λ("~m~":Distribution("~ty~")).(if massD("~m~")=0 then "
			~"scaleD(massD("~successes~"),"~error~") else bindD("~m~","~branch~")))";
		auto first="scaleD("~errorMass(d,"ℝ")~","~error~")";
		return "(λ("~d~":"~kernelType("ℝ")~").addD("~first~","~second~"))("~source~")";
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
		string resume(string z){ return bindPattern(def.e1,z,ℝ(),def,env,next); }
		auto x=fresh();
		auto local=env.dup;
		local[dest]=x;
		auto l=observedScalar(operand,local), r=observedScalar(target,local);
		if(!r.term && cast(Identifier)observationOperand(operand) && !refersTo(target,dest) &&
				!continuousSite(observationOperand(target)))
			return observedPair(def,target,env,next);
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
		if(!o || !id) return null;
		auto dest=destination(id,mapping.replacements);
		auto def=cast(DefineExp)binding;
		auto lhs=def?cast(Identifier)def.e1:null;
		if(lhs && lhs.type is ℝ() && freshExpression(def.e2) && id.type is mapping.e2.type &&
				!continuousSite(observationOperand(mapping.e2))){
			auto prior=destination(lhs,def.replacements);
			if(!refersTo(mapping.e2,prior)) foreach(reverse;[false,true]){
				auto u=cast(Identifier)observationOperand(reverse?o.val:o.var);
				auto v=cast(Identifier)observationOperand(reverse?o.var:o.val);
				if(u && v && refersTo(u,prior) && refersTo(v,dest))
					return observedPair(def,mapping.e2,env,next,mapping);
			}
		}
		if(id.type !is ℝ()) return null;
		foreach(reverse;[false,true]){
			auto use=cast(Identifier)observationOperand(reverse?o.val:o.var);
			if(!use || !refersTo(use,dest)) continue;
			auto target=reverse?o.var:o.val;
			if(refersTo(target,dest)) return null;
			return observedAssignment(binding,new CObserveExp(mapping.e2,target),env,(Env after)=>
				bindPattern(mapping.e1,observedScalar(mapping.e2,after).term,ℝ(),mapping,after,next));
		}
		return null;
	}
}
