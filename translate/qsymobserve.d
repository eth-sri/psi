// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymobserve;

import ast.expression;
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

Expression unscopedStatement(Expression e){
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

Expression observationOperand(Expression e){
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

// A continuous draw, followed by pure scalar assignments and filters,
// then an observation of a coordinate computed by that block. The two
// exporters walk the same checked operations in their original order.
struct GraphStep {
	import ast.declaration : Declaration;
	ObserveExp guard;
	Identifier name;
	Declaration dest;
	Expression value;
}

struct GraphObservation {
	DefineExp binding;
	GraphStep[] steps;
	GraphStep named;
	CObserveExp site;
	FunctionDef observer;
	bool resumeCaller;
	DefineExp store;
	Expression operand, target;
	bool joint;
	size_t end;
}

// A nontrivial target is a separate computation. Evaluate it once in
// its original type, then widen the sampled value for the fibre.
bool graphTargetExpression(Expression e){
	e=observationOperand(e);
	return !cast(LiteralExp)e && !cast(Identifier)e;
}

GraphObservation graphObservation(Expression[] seq){
	import ast.lexer : Tok;
	import ast.parser : binaryOps;
	import ast.type : freeIdentifiers, ℝ;
	import ast.semantic_ : typeForDecl;
	import ast.declaration : Declaration;
	import std.algorithm : endsWith;

	GraphObservation result;
	if(seq.length<2) return result;
	auto first=cast(DefineExp)unscopedStatement(seq[0]);
	auto lhs=first?cast(Identifier)first.e1:null;
	if(!lhs || lhs.type !is ℝ() || !continuousSite(observationOperand(first.e2))) return result;
	result.binding=first;
	Declaration[] locals=[lhs.meaning];
	bool uses(Expression e){
		foreach(id;e.freeIdentifiers) if(id.meaning)
			foreach(local;locals) if(id.meaning.canonicalSource is local.canonicalSource) return true;
		return false;
	}
	foreach(i,s;seq[1..$]){
		auto e=unscopedStatement(s);
		// A direct helper whose first operation observes its argument
		// consumes the same graph whether its result is returned,
		// stored or discarded. Preserve the continuation in its caller.
		auto ret=cast(ReturnExp)e;
		auto store=cast(DefineExp)e;
		auto call=cast(CallExp)observationOperand(ret?ret.e:store?store.e2:e);
		Expression target;
		if(auto fd=observingFunction(call,target)){
			if(!uses(call.arg) || uses(target) || fd.ret !is call.type) break;
			if(store && (!cast(Identifier)store.e1 || store.e1.type !is fd.ret || store.witnesses.length)) break;
			result.observer=fd;
			result.operand=call.arg;
			result.target=target;
			result.site=cast(CObserveExp)unscopedStatement(fd.body_.s[0]);
			result.resumeCaller=!ret;
			result.store=store;
			result.end=i+2;
			return result;
		}
		if(auto o=cast(CObserveExp)e){
			if(!result.steps.length) break;
			auto l=uses(o.var), r=uses(o.val);
			if(!l && !r) break;
			result.joint=l && r;
			result.operand=l?o.var:o.val;
			result.target=l?o.val:o.var;
			// A fresh primitive on either side supplies its own coordinate,
			// even if its parameters refer to a previous filtered draw.
			// Leave it in the ordinary density-at-target rule.
			if(continuousSite(observationOperand(result.target)) ||
					continuousSite(observationOperand(result.operand))) break;
			result.site=o;
			result.end=i+2;
			return result;
		}
		if(auto o=cast(ObserveExp)e){
			result.steps~=GraphStep(o);
			continue;
		}
		Identifier id;
		AAssignExp.Replacement[] changes;
		Expression value;
		if(auto def=cast(DefineExp)e){
			id=cast(Identifier)def.e1;
			changes=def.replacements;
			value=def.e2;
		}else if(auto update=cast(AAssignExp)e){
			id=cast(Identifier)update.e1;
			changes=update.replacements;
			if(cast(AssignExp)update) value=update.e2;
			static foreach(op;binaryOps) static if(op.endsWith("←") && op!="←")
				if(auto a=cast(BinaryExp!(Tok!op))update) value=a.operation;
		}
		if(!id || !value || continuousSite(observationOperand(value))) break;
		auto dest=id.meaning;
		foreach(r;changes) if(r.previous is dest || dest.isSplitFrom(r.previous)){ dest=r.new_; break; }
		// An explicitly named independent target retains its original type
		// and is visible to the continuation. It must be the last binding
		// before the site, so no filter can cross its potential faults.
		if(cast(DefineExp)e && result.steps.length && i+2<seq.length && !uses(value))
			if(auto o=cast(CObserveExp)unscopedStatement(seq[i+2])) foreach(reverse;[false,true]){
				auto operand=reverse?o.val:o.var;
				auto id2=cast(Identifier)observationOperand(reverse?o.var:o.val);
				if(!id2 || id2.meaning !is dest || !uses(operand) || continuousSite(observationOperand(operand))) continue;
				foreach(v;operand.freeIdentifiers) if(v.meaning is dest) return GraphObservation.init;
				result.named=GraphStep(null,id,dest,value);
				result.operand=operand;
				result.target=value;
				result.site=o;
				result.end=i+3;
				return result;
			}
		if(typeForDecl(dest) !is ℝ()) break;
		result.steps~=GraphStep(null,id,dest,value);
		locals~=dest;
	}
	return GraphObservation.init;
}

// A filtered sampler is a graph of primitive coordinates. Carry the
// pointwise predicate through the call. Taking an ordinary distribution
// first can lose whether a particular point (e.g. an endpoint) is kept.
struct FilteredSource {
	FunctionDef callee;
	Expression argument, value, result;
	Expression[] draws;
	Identifier name;
	ObserveExp[] filters;
}

FilteredSource filteredSource(Expression e){
	import ast.type : ℝ, freeIdentifiers;
	auto c=cast(CallExp)observationOperand(e);
	if(!c || c.isSquare || c.argumentsFirst) return FilteredSource.init;
	auto f=cast(Identifier)c.e;
	auto fd=f && f.meaning?cast(FunctionDef)f.meaning.canonicalSource:null;
	if(!fd || !fd.body_ || fd.body_.s.length<3 || fd.ret !is ℝ() || fd.isSquare ||
			fd.params.length>1 || (fd.params.length && (fd.isTuple || fd.ftype.dom !is ℝ()))) return FilteredSource.init;
	auto seq=fd.body_.s;
	auto b=cast(DefineExp)unscopedStatement(seq[0]);
	auto r=cast(ReturnExp)unscopedStatement(seq[$-1]);
	auto id=b?cast(Identifier)b.e1:null;
	if(!id || id.type !is ℝ() || b.replacements.length || !r || !r.e) return FilteredSource.init;
	bool usesDraw;
	foreach(v;r.e.freeIdentifiers)
		if(v.meaning && v.meaning.canonicalSource is id.meaning.canonicalSource) usesDraw=true;
	if(!usesDraw) return FilteredSource.init;
	FilteredSource g;
	g.argument=c.arg;
	g.value=b.e2;
	g.name=id;
	g.result=r.e;
	foreach(step;seq[1..$-1]){
		auto o=cast(ObserveExp)unscopedStatement(step);
		if(!o) return FilteredSource.init;
		g.filters~=o;
	}
	// Follow arithmetic, never descend into a binder, a branch or an
	// opaque call. Preserve the order of the primitive samples.
	bool coordinate(Expression v){
		v=observationOperand(v);
		if(continuousSite(v)){
			g.draws~=v;
			return true;
		}
		if(auto b=cast(ABinaryExp)v)
			return coordinate(b.e1) && coordinate(b.e2);
		if(auto u=cast(UMinusExp)v) return coordinate(u.e);
		return !!cast(Identifier)v || !!cast(LiteralExp)v;
	}
	if(!coordinate(b.e2) || !g.draws.length) return FilteredSource.init;
	g.callee=fd;
	return g;
}

mixin template QObserve(){
	import qsymobserve : filteredSource, GraphObservation, graphTargetExpression, continuousSite, observingFunction, observationOperand, unscopedStatement;
	import ast.expression, ast.declaration, ast.type;
	import ast.semantic_ : isPreludeCall;
	import qsym.number : Rational, BigInt;
	import qsymcontinuous : ContinuousLaw;
	import samplefrom : Token;
	import std.conv : text;

	// Facts about the *current* values, including parameters on a call
	// edge. A fixed external real can retain a symbolic domain guard. A
	// changing argument reaching a critical fibre cannot inherit that
	// guarantee. Unknown facts leave the ordinary source rules in charge.
	private enum Coordinate {
		unknown, literal, zero, regular, throughZero, critical, collapsed, shiftedAtom, opaque
	}
	private alias Coordinates = Coordinate[Declaration];

	private Coordinate coordinateOf(Expression e,Coordinates values){
		alias K=Coordinate;
		e=observationOperand(e);
		if(auto id=cast(Identifier)e){
			for(auto d=id.meaning;d;d=d.splitFrom) if(auto k=d in values) return *k;
			return K.unknown;
		}
		if(auto a=cast(TypeAnnotationExp)e) return coordinateOf(a.e,values);
		if(auto a=cast(UMinusExp)e) return coordinateOf(a.e,values);
		if(auto lit=cast(LiteralExp)e){
			auto n=lit.asIntegerConstant();
			return n && n.get()==0?K.zero:K.literal;
		}
		if(auto power=cast(PowExp)e){
			auto n=power.e2.asIntegerConstant();
			if(!n || n.get()<=0) return K.unknown;
			auto base=coordinateOf(power.e1,values);
			return n.get()>1 && base==K.throughZero?K.critical:base;
		}
		if(auto product=cast(MulExp)e){
			auto l=coordinateOf(product.e1,values), r=coordinateOf(product.e2,values);
			foreach(reverse;[false,true]) if((reverse?r:l)==K.zero){
				auto other=reverse?l:r;
				if(other==K.throughZero || other==K.regular) return K.collapsed;
				if(other==K.literal || other==K.zero) return K.zero;
			}
		}
		if(cast(AddExp)e || cast(SubExp)e){
			auto b=cast(ABinaryExp)e;
			auto l=coordinateOf(b.e1,values), r=coordinateOf(b.e2,values);
			if(l==K.zero) return r;
			if(r==K.zero) return l;
			// A deterministic shift of a collapsed draw cannot supply a
			// coordinate for a changing recursive argument. Keep the
			// known off-target case distinct from an unresolved center.
			if(l==K.collapsed && r==K.unknown && b.e2.isDeterministic() ||
					r==K.collapsed && l==K.unknown && b.e1.isDeterministic())
				return K.shiftedAtom;
		}
		auto c=cast(CallExp)e;
		if(!c) return K.unknown;
		if(auto inst=cast(CallExp)c.e) if(inst.isSquare && isPreludeCall(inst)=="sample")
			return coordinateOf(c.arg,values)==K.opaque?K.opaque:K.unknown;
		auto args=cast(TupleExp)c.arg;
		if(!args || args.e.length!=2) return K.unknown;
		auto a=args.e[0], b=args.e[1];
		auto op=isPreludeCall(c);
		if(op=="uniform"){
			foreach(id;c.arg.freeIdentifiers) return K.unknown;
			auto lo=observedScalar(a,null), hi=observedScalar(b,null);
			if(lo.constant && hi.constant && lo.value<hi.value)
				return lo.value<=Rational(0) && hi.value>=Rational(0)?K.throughZero:K.regular;
		}
		if(op=="gauss" || op=="laplace"){
			auto width=b.asIntegerConstant();
			if(width && width.get()>0) return K.throughZero;
			if(coordinateOf(a,values)==K.zero && coordinateOf(b,values)==K.zero) return K.collapsed;
		}
		return K.unknown;
	}

	private void checkObservationInputs(FunctionDef fd, Coordinates values=null,
			bool edge=false, bool self=false){
		import ast.semantic_ : isPreludeSymbol;
		alias K=Coordinate;
		if(!fd.body_ || fd.isSquare || fd.isConstructor || isPreludeSymbol(fd)) return;
		if(!edge && !queryFrame.function_) foreach(p;fd.params)
			if(auto inst=cast(CallExp)p.vtype) if(inst.isSquare && isPreludeCall(inst)=="Distribution")
				values[p]=K.opaque;
		Declaration latestDraw;
		foreach(stmt;fd.body_.s){
			auto e=unscopedStatement(stmt);
			if(auto o=cast(CObserveExp)e){
				foreach(reverse;[false,true]){
					auto source=coordinateOf(reverse?o.val:o.var,values);
					auto other=reverse?o.var:o.val;
					auto target=coordinateOf(other,values);
					// A regular opposite operand remains available, including
					// an observation of a point against fresh continuous noise.
					if(target==K.regular || target==K.throughZero && (source!=K.critical ||
							continuousSite(observationOperand(other)) || latestDraw && refersTo(other,latestDraw))) continue;
					if(source==K.critical && target==K.zero && self)
						throw new Exception(text("a recursive observation needs a regular fibre for its changing arguments at ",o.loc));
					if(source==K.opaque && (target==K.literal || target==K.zero) ||
							(source==K.collapsed || self && source==K.shiftedAtom) && target==K.zero ||
							source==K.critical && target==K.throughZero)
						throw new Exception(text("cobserve needs a fresh continuous coordinate in its incoming joint at ",o.loc));
				}
				continue;
			}
			Expression predicate;
			if(auto guard=cast(ObserveExp)e) predicate=guard.e;
			if(auto guard=cast(AssertExp)e) predicate=guard.e;
			if(predicate){
				// Filtering may remove a critical point from this value's
				// support. A later assignment starts with its own facts.
				foreach(id;predicate.freeIdentifiers) if(id.meaning) values[id.meaning]=K.unknown;
				continue;
			}
			// Validate the actual inputs of directly observed helpers and
			// recursive back edges. Never expand a recursive call graph.
			if(!edge) containsInScope(e,(Expression sub){
				auto c=cast(CallExp)sub;
				if(!c || c.isSquare || isPreludeCall(c)) return false;
				auto callee=receiverMethod(c);
				if(!callee) if(auto f=cast(Identifier)c.e) if(f.meaning)
					callee=cast(FunctionDef)f.meaning.canonicalSource;
				if(!callee || !callee.body_ || !callee.params.length || isPreludeSymbol(callee) ||
						!containsInScope(callee.body_,(a)=>!!cast(CObserveExp)a)) return false;
				auto tuple=cast(TupleExp)c.arg;
				auto args=tuple?tuple.e:[c.arg];
				if(args.length!=callee.params.length) return false;
				Coordinates inner;
				foreach(i,p;callee.params) inner[p]=coordinateOf(args[i],values);
				checkObservationInputs(callee,inner,true,callee is fd);
				return false;
			});
			if(auto b=cast(DefineExp)e){
				if(auto id=cast(Identifier)b.e1){
					auto dest=destination(id,b.replacements);
					values[dest]=coordinateOf(b.e2,values);
					if(continuousSite(observationOperand(b.e2))) latestDraw=dest;
				}
			}else if(auto b=cast(AAssignExp)e){
				if(auto id=cast(Identifier)b.e1){
					auto dest=destination(id,b.replacements);
					values[dest]=cast(AssignExp)b?coordinateOf(b.e2,values):K.unknown;
					if(cast(AssignExp)b && continuousSite(observationOperand(b.e2))) latestDraw=dest;
				}
			}
		}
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

	private Scalar observedScalar(Expression e, Env env,string[Expression] axes=null){
		e=observationOperand(e);
		if(auto axis=e in axes) return Scalar(*axis);
		if(auto a=cast(TypeAnnotationExp)e){
			if(!isSubtype(a.e.type,a.type)) return Scalar.init;
			return observedScalar(a.e,env,axes);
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
		if(auto t=cast(IteExp)e){
			if(!t.then || !t.othw || t.then.s.length!=1 || t.othw.s.length!=1) return Scalar.init;
			auto test=observedPredicate(t.cond,env);
			auto a=observedScalar(t.then.s[0],env), b=observedScalar(t.othw.s[0],env);
			if(!test || !a.term || !b.term || a.constant || b.constant) return Scalar.init;
			return Scalar("(if "~test~" then "~a.term~" else "~b.term~")");
		}
		auto ty=isNumericTy(e.type);
		if(!ty || ty>NumericType.ℝ) return Scalar.init;
		if(cast(Identifier)e){
			if(auto v=trivial(e,env)) return Scalar(coerceValue(v,e.type,ℝ(),env));
			return Scalar.init;
		}
		if(auto u=cast(UMinusExp)e){
			auto a=observedScalar(u.e,env,axes);
			if(!a.term) return Scalar.init;
			return a.constant?literalScalar(-a.value):Scalar("(-"~a.term~")");
		}
		auto b=cast(ABinaryExp)e;
		if(!b) return Scalar.init;
		auto l=observedScalar(b.e1,env,axes), r=observedScalar(b.e2,env,axes);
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

	private string filteredScore(Expression draw,string y,Env env,string continuation){
		auto g=filteredSource(draw);
		auto fd=g.callee;
		if(!fd || fd in env || hasScopeQuery(fd)) return null;
		auto inner=env.dup;
		if(fd.params.length){
			auto arg=observedScalar(g.argument,env);
			if(!arg.term) return null;
			inner[fd.params[0]]=arg.term;
		}else if(!cast(TupleExp)g.argument) return null;
		// Leave the earlier draws bound in order. The last axis supplies
		// a regular fibre, then marginalize every local coordinate before
		// scoring the caller (which cannot see any of the helper's locals).
		string[Expression] axes;
		ContinuousLaw[] laws;
		foreach(site;g.draws){
			auto primitive=primitiveLaw(site,inner);
			if(primitive.kind==Token.none || site in axes) return null;
			laws~=primitive;
			axes[site]=fresh();
		}
		auto law=laws[$-1], x=axes[g.draws[$-1]];
		auto value=observedScalar(g.value,inner,axes);
		if(!value.term) return null;
		inner[g.name.meaning]=value.term;
		auto mask=law.support(x);
		foreach(filter;g.filters){
			auto predicate=observedPredicate(filter.e,inner);
			if(!predicate) return null;
			mask="("~mask~")∧"~predicate;
		}
		auto map=observedScalar(g.result,inner);
		if(!map.term) return null;
		auto binder="λ("~x~":ℝ).";
		auto fibre="(maskedGraphD("~binder~"("~mask~"),"~binder~map.term~"))("~y~")";
		auto kernel="weightD("~binder~law.weight(x)~","~fibre~")";
		if(laws.length==1) return "bindD("~kernel~","~binder~continuation~")";
		foreach_reverse(i,site;g.draws[0..$-1])
			kernel="bindD("~laws[i].distribution(fresh())~",λ("~axes[site]~":ℝ)."~kernel~")";
		return "scaleD(massD("~kernel~"),"~continuation~")";
	}

	private string scoreAt(Expression draw,string y,Env env,string continuation){
		auto law=primitiveLaw(draw,env);
		if(law.kind!=Token.none){
			auto w=law.weight(y), active=law.support(y);
			if(active!="true") w="["~active~"]*"~w;
			return "scaleD("~w~","~continuation~")";
		}

		if(auto result=filteredScore(draw,y,env,continuation)) return result;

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
		if(t.term) return scoreAt(o.var,t.term,env,next(env));
		// A nondegenerate primitive is a pure probability kernel.
		// Read the target once with its own checks and evaluate the
		// likelihood only on success. A failed read sees mass one.
		if(primitiveLaw(o.var,env).kind==Token.none || hasReceiverCall(o.val) ||
				containsInScope(o.val,(e)=>!!cast(AAssignExp)e || isScopeQuery(e))) return null;
		return stateValue(o.val,env,(string v,Env after)=>
			scoreAt(o.var,coerceValue(v,o.val.type,ℝ(),after),env,next(after)));
	}

	private static bool refersTo(Expression e,Declaration d){
		foreach(id;e.freeIdentifiers)
			if(id.meaning && id.meaning.canonicalSource is d.canonicalSource) return true;
		return false;
	}

	private bool[FunctionDef] observing;
	import qsymjointobserve : JointSources, jointArguments, observedJoint;
	private JointSources jointSources;

	private string jointCall(CallExp call, Env env) {
		auto sources=jointArguments(call,jointSources);
		if(!sources.length) return null;
		string f;
		{
			auto outer=jointSources;
			jointSources=sources;
			scope(exit) jointSources=outer;
			f=trivial(call.e,env);
		}
		if(!f) return null;
		return bindAs(call.arg,(cast(FunTy)call.e.type).dom,env,(v)=>"("~f~")("~v~")");
	}

	private string jointSample(Expression[] seq,Env env,Expression resultType,Fallthrough next) {
		auto g=observedJoint(seq,jointSources);
		if(!g.producer) return null;
		auto f=g.producer;
		auto ty=typeName(f.ret,env);
		auto locals=env.dup;
		string name, value;
		if(g.parameter) {
			value=trivial(g.parameter,env);
			if(!value) return null;
			name=fresh();
			locals[g.parameter.meaning]=name;
		}
		auto outer=answerType;
		string raw,score;
		{
			answerType=ty;
			scope(exit) answerType=outer;
			raw=statements(f.body_.s,locals,f.ret,(Env unused)=>reject(ty));
			score=statements(g.scored,locals,f.ret,(Env unused)=>reject(ty));
		}
		auto z=fresh();
		auto normalized="scaleD(1/"~z~","~score~")";
		import astopt : noCheck;
		if(!noCheck) normalized="(if "~z~"≠0 then "~normalized~" else "~fault(ty)~")";
		auto law="(λ("~z~":ℝ)."~normalized~")(massD("~raw~"))";
		if(name) law="(λ("~name~":"~typeName(g.parameter.type,env)~")."~law~")("~value~")";
		return sequence(law,ty,outer,(v)=>bindPattern(g.binding.e1,v,f.ret,g.binding,env,
			(Env after)=>statements(g.unpack,after,resultType,next)));
	}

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

	// Every point of an observation matters, including sets that would be
	// null for an ordinary draw. Keep the predicate in the fibre mask.
	private string observedPredicate(Expression e,Env env){
		e=observationOperand(e);
		if(auto n=cast(UNotExp)e){
			auto t=observedPredicate(n.e,env);
			return t?"(¬"~t~")":null;
		}
		auto b=cast(ABinaryExp)e;
		if(!b) return e.type is Bool()?trivial(e,env):null;
		if(cast(AndExp)b || cast(AndThenExp)b || cast(OrExp)b || cast(OrElseExp)b){
			auto left=observedPredicate(b.e1,env), right=observedPredicate(b.e2,env);
			if(!left || !right) return null;
			auto op=(cast(AndExp)b || cast(AndThenExp)b)?"∧":"∨";
			return "("~left~op~right~")";
		}
		auto l=observedScalar(b.e1,env), r=observedScalar(b.e2,env);
		if(!l.term || !r.term) return null;
		string op;
		if(cast(LtExp)b) op="<";
		if(cast(LeExp)b) op="≤";
		if(cast(GtExp)b) op=">";
		if(cast(GeExp)b) op="≥";
		if(cast(EqExp)b || cast(NeqExp)b) op="=";
		if(!op) return null;
		auto test="("~l.term~op~r.term~")";
		return cast(NeqExp)b?"(¬"~test~")":test;
	}

	private string observedGraph(GraphObservation graph,Env env,Fallthrough next){
		auto law=primitiveLaw(graph.binding.e2,env);
		if(law.kind==Token.none) return null;
		auto x=fresh();
		auto local=env.dup;
		auto id=cast(Identifier)graph.binding.e1;
		local[destination(id,graph.binding.replacements)]=x;
		auto mask=law.support(x);
		struct Write {
			Declaration dest;
			string name, value;
		}
		Write[] writes;
		foreach(step;graph.steps){
			if(step.guard){
				auto test=observedPredicate(step.guard.e,local);
				if(!test) return null;
				mask="("~mask~")∧"~test;
			}else{
				auto value=observedScalar(step.value,local);
				if(!value.term) return null;
				local[step.dest]=value.term;
				// The graph may substitute early, but a write binds a value
				// in the following statement. Retain the strict assignment.
				writes~=Write(step.dest,fresh(),value.term);
			}
		}
		auto map=observedScalar(graph.operand,local);
		auto target=graph.target;
		if(!map.term || !isNumericTy(target.type) || isNumericTy(target.type)>NumericType.ℝ ||
				hasReceiverCall(target) || containsInScope(target,(e)=>!!cast(AAssignExp)e || isScopeQuery(e)))
			return null;
		auto binder="λ("~x~":ℝ).";
		if(auto fd=graph.observer){
			if(fd in observing || fd in env || hasScopeQuery(fd) ||
					updatingMethod || (!graph.resumeCaller && typeName(fd.ret,env)!=answerType)) return null;
		}
		string at(string y){
			auto fibre="(maskedGraphD("~binder~"("~mask~"),"~binder~map.term~"))("~y~")";
			auto kernel="weightD("~binder~law.weight(x)~","~fibre~")";
			foreach(w;writes) local[w.dest]=w.name;
			string rest;
			if(auto fd=graph.observer){
				auto p=fresh(), inner=local.dup;
				inner[fd.params[0]]=p;
				auto arg=observedScalar(graph.operand,local).term;
				auto ty=typeName(fd.ret,env);
				{
					auto saved=answerType;
					observing[fd]=true;
					answerType=ty;
					scope(exit){ observing.remove(fd); answerType=saved; }
					rest=functionBody(fd,inner,1);
				}
				if(graph.resumeCaller) rest=sequence(rest,ty,answerType,(v)=>
					graph.store?bindPattern(graph.store.e1,v,fd.ret,graph.store,local,next):next(local));
				rest="(λ("~p~":ℝ)."~rest~")("~arg~")";
			}else rest=next(local);
			foreach_reverse(w;writes)
				rest="(λ("~w.name~":ℝ)."~rest~")("~w.value~")";
			return "bindD("~kernel~","~binder~rest~")";
		}
		if(graph.joint){
			auto t=observedScalar(target,local);
			if(!t.term) return null;
			map.term="("~map.term~"-"~t.term~")";
			return at("(0:ℝ)");
		}
		if(!graph.named.name && !graphTargetExpression(target)){
			auto n=observedScalar(target,env);
			return n.term?at(n.term):null;
		}
		auto other=expr(target,env), ty=typeName(target.type,env), y=fresh();
		if(graph.named.name) local[graph.named.dest]=y;
		auto branch="λ("~y~":"~ty~")."~at(coerceValue(y,target.type,ℝ(),env));
		if(!tagged) return "bindD("~other~","~branch~")";

		// A failed target is evaluated after the earlier observations.
		// Its error therefore sees the mass of the restricted prior.
		auto prior="weightD("~binder~"["~mask~"]*"~law.weight(x)~",lebesgueD())";
		auto m=fresh();
		return "bindD("~other~",λ("~m~":Distribution("~ty~")).(if massD("~m~")=0 then "
			~"scaleD(massD("~prior~"),"~fault(answerType)~") else bindD("~m~","~branch~")))";
	}

	// Certify an affine denominator by evaluating both endpoints of the
	// closed support. A pole even at an endpoint invalidates this chart.
	private bool separated(DefineExp def,Declaration axis,Expression e,Env env){
		auto c=cast(CallExp)observationOperand(def.e2);
		if(!c || isPreludeCall(c)!="uniform") return false;
		auto args=cast(TupleExp)c.arg;
		if(!args || args.e.length!=2) return false;
		auto lo=observedScalar(args.e[0],env),hi=observedScalar(args.e[1],env);
		if(!lo.constant || !hi.constant || lo.value>=hi.value) return false;
		bool affine(Expression x,out Rational a,out Rational b){
			x=observationOperand(x);
			if(auto id=cast(Identifier)x){
				if(!refersTo(id,axis)) return false;
				a=Rational(1);
				return true;
			}
			if(!refersTo(x,axis)){
				auto k=observedScalar(x,env);
				if(!k.constant) return false;
				b=k.value;
				return true;
			}
			if(auto neg=cast(UMinusExp)x){
				if(!affine(neg.e,a,b)) return false;
				a=-a; b=-b;
				return true;
			}
			auto op=cast(ABinaryExp)x;
			Rational d,f;
			if(!op || !affine(op.e1,a,b) || !affine(op.e2,d,f)) return false;
			if(cast(AddExp)op){ a=a+d; b=b+f; }
			else if(cast(SubExp)op){ a=a-d; b=b-f; }
			else if(cast(MulExp)op && (a.zero || d.zero)){ a=a*f+b*d; b=b*f; }
			else return false;
			return a.words<=128 && b.words<=128;
		}
		Rational a,b;
		if(!affine(e,a,b)) return false;
		auto lower=a*lo.value+b,upper=a*hi.value+b;
		return lower*upper>Rational(0);
	}

	// A computed source exposes only its density at the candidate roots.
	// Keep the map intact. The graph solver has to establish regularity
	// only where the density is defined and nonzero. In particular the
	// inverse Jacobian must never scale an earlier assertion failure.
	private string observedDensityMap(Expression draw, Env env, string x, string map,
			string target, string rest){
		auto source=exprAs(draw,ℝ(),env);
		auto d=fresh(), binder="λ("~x~":ℝ).";
		auto weight="densityAtD("~successPart(d,"ℝ")~","~x~")";
		auto mask=binder~"nonzeroR("~weight~")";
		auto fibre="(maskedGraphD("~mask~","~binder~map~"))("~target~")";
		auto result="bindD(weightD("~binder~weight~","~fibre~"),"~binder~rest~")";
		if(tagged){
			auto prior="scaleD("~errorMass(d,"ℝ")~","~fault(answerType)~")";
			result="addD("~prior~","~result~")";
		}
		return "(λ("~d~":"~kernelType("ℝ")~")."~result~")("~source~")";
	}

	private string observedAssignment(Expression binding,CObserveExp o,Env env,Fallthrough next,DefineExp store=null){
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
		string valid;
		if(!l.term && r.term && !refersTo(target,dest)) if(auto frac=cast(DivExp)observationOperand(operand)){
			auto n=observedScalar(frac.e1,local),d=observedScalar(frac.e2,local);
			if(!n.term || !d.term || d.constant) return null;
			auto ratio="("~n.term~"/"~d.term~")";
			if(refersTo(frac.e2,dest)){
				if(!separated(def,dest,frac.e2,env)) return null;
				l.term="(if nonzeroR("~d.term~") then "~ratio~" else ("~r.term~"+(1:ℝ)))";
			}else{
				valid="nonzeroR("~d.term~")";
				l.term=ratio;
			}
			if(store){
				auto tail=next;
				next=(Env after){
					auto variable=fresh();
					auto cont=bindPattern(store.e1,variable,ℝ(),store,after,tail);
					return "(λ("~variable~":ℝ)."~cont~")("~ratio~")";
				};
			}
		}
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
		if(law.kind==Token.none){
			if(valid || store) return null;
			return observedDensityMap(def.e2,env,x,map,at,resume(x));
		}
		auto mask="λ("~x~":ℝ).("~law.support(x)~")";
		auto fibre="(maskedGraphD("~mask~",λ("~x~":ℝ)."~map~"))("~at~")";
		auto kernel="weightD(λ("~x~":ℝ)."~law.weight(x)~","~fibre~")";
		auto result="bindD("~kernel~",λ("~x~":ℝ)."~resume(x)~")";
		return valid?"(if "~valid~" then "~result~" else "~fault(answerType)~")":result;
	}

	// A named, pure map is a let-binding. Rebuild it from the bound
	// coordinate in the continuation so both source names stay in scope.
	private string observedMapping(Expression binding,DefineExp mapping,Expression site,Env env,
			Fallthrough next){
		auto o=cast(CObserveExp)site;
		auto id=cast(Identifier)mapping.e1;
		if(!o || !id) return null;
		// Retain the assignment as a strict let when a piecewise map
		// is used again by the continuation.
		if(cast(IteExp)observationOperand(mapping.e2)) return null;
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
			if(auto frac=cast(DivExp)observationOperand(mapping.e2))
				if(!observedScalar(frac.e2,env).constant)
					return observedAssignment(binding,new CObserveExp(mapping.e2,target),env,next,mapping);
			return observedAssignment(binding,new CObserveExp(mapping.e2,target),env,(Env after)=>
				bindPattern(mapping.e1,observedScalar(mapping.e2,after).term,ℝ(),mapping,after,next));
		}
		return null;
	}
}
