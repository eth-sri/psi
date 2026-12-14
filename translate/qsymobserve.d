// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymobserve;

mixin template QObserve(){
	import ast.expression, ast.declaration, ast.type;
	import ast.semantic_ : isPreludeCall, isPreludeSymbol;
	import astopt : noCheck;
	import qsym.number : Rational, BigInt;
	import qsymcontinuous : ContinuousLaw;
	import samplefrom : Token;
	import std.conv : text;
	import std.array : join;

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

	private struct SignFacts {
		bool nonnegative, nonzero;
	}

	// Only total, effect-free arithmetic can move across a stochastic bind.
	// In an affine dependence on the fresh coordinate we also retain its
	// exact constant derivative. All other state variables remain parameters.
	private struct Scalar {
		string term;
		bool constant, axis, ambient, affine;
		Rational value, slope;
		SignFacts sign;
		bool fixedInputs; // all non-coordinate variables come from the open entry
		bool nonnegative() const { return constant?value>=Rational(0):sign.nonnegative; }
		bool nonzero() const { return constant?!value.zero:sign.nonzero; }
		bool positive() const { return nonnegative && nonzero; }
	}

	// Keys denote bound qsym values. Assigning a new PSI value or entering
	// a recursive loop body gives the variable a different key.
	private SignFacts[string] observedFacts;

	private bool[string] fixedInputs;
	private bool usedFixedInputs;

	// Compiling a kernel for an external caller fixes its numeric inputs
	// pointwise. A local stochastic bind, assignment or recursive call cannot
	// introduce another entry parameter.
	private string fixedInputBody(FunctionDef fd,Env env,string self){
		foreach(p;fd.params){
			auto ty=isNumericTy(p.vtype);
			if(ty && ty<=NumericType.ℝ) fixedInputs[env[p]]=true;
		}
		scope(exit){ fixedInputs=null; usedFixedInputs=false; }
		auto body=functionBody(fd,env);
		if(usedFixedInputs && recursive[self])
			throw new Exception("a recursive observation needs a regular fibre for its changing arguments");
		return body;
	}

	private string afterObservedTest(Expression condition,Env env,Fallthrough next){
		auto test=cast(ABinaryExp)observationOperand(condition);
		if(!test) return next(env);
		bool nonnegative, nonzero;
		bool reversed=isZero(test.e1);
		if(!reversed && !isZero(test.e2)) return next(env);
		Expression variable=reversed?test.e2:test.e1;
		auto id=cast(Identifier)observationOperand(variable);
		if(id is null || id.meaning is null) return next(env);
		if(cast(NeqExp)test) nonzero=true;
		else if(reversed?!!cast(LtExp)test:!!cast(GtExp)test) nonnegative=nonzero=true;
		else if(reversed?!!cast(LeExp)test:!!cast(GeExp)test) nonnegative=true;
		else return next(env);
		auto key=splitValue(id.meaning,env);
		if(!key) return next(env);
		return withObservedFacts(key,SignFacts(nonnegative,nonzero),env,next);
	}

	private string withObservedFacts(string key,SignFacts facts,Env env,Fallthrough next){
		if(!key || facts==SignFacts.init) return next(env);
		auto previous=observedFacts.get(key,SignFacts.init);
		auto known=SignFacts(previous.nonnegative || facts.nonnegative, previous.nonzero || facts.nonzero);
		if(known==previous) return next(env);
		observedFacts[key]=known;
		scope(exit){
			if(previous==SignFacts.init) observedFacts.remove(key);
			else observedFacts[key]=previous;
		}
		return next(env);
	}

	// An argument with no free names keeps its sign regardless of effects
	// in earlier arguments. Attach facts to the bound parameter value only
	// while compiling this particular closed application.
	private string withLiteralArgumentFacts(FunctionDef fd,Expression actual,Env env,
			ref bool used,string delegate() body){
		if(!actual || !containsInScope(fd.body_,(e)=>!!cast(CObserveExp)e)) return body();
		auto tuple=cast(TupleExp)observationOperand(actual);
		auto args=fd.isTuple && tuple?tuple.e:[actual];
		if(args.length!=fd.params.length) return body();
		bool active;
		string scoped(size_t i){
			if(i==args.length) return body();
			auto arg=args[i], p=fd.params[i];
			auto ty=isNumericTy(p.vtype);
			if(ty && ty<=NumericType.ℝ && !containsInScope(arg,(a)=>!!cast(Identifier)a)){
				auto value=observedScalar(arg,null);
				if(value.term && (value.nonzero || value.nonnegative)){
					active=true;
					return withObservedFacts(env[p],SignFacts(value.nonnegative,value.nonzero),env,
						(Env _)=>scoped(i+1));
				}
			}
			return scoped(i+1);
		}
		auto result=scoped(0);
		used=active;
		return result;
	}

	// A first-class normalized law may carry its source callback through
	// a local binding. Use the bound qsym value as the key so assignment and
	// branch merges cannot attach the old chart to a different distribution.
	private GenericClosure[string] inferredSources;

	private GenericClosure inferredSource(Expression value,Env env){
		value=observationOperand(value);
		auto type=cast(CallExp)value.type;
		if(!type || !type.isSquare || isPreludeSymbol(cast(Identifier)type.e)!="Distribution" ||
				(type.arg !is ℝ() && type.arg !is Bool() && !type.arg.isTupleTy))
			return GenericClosure.init;
		if(auto id=cast(Identifier)value){
			auto key=splitValue(id.meaning,env);
			return inferredSources.get(key,GenericClosure.init);
		}
		auto infer=cast(CallExp)value;
		if(!infer || inferenceName(infer,env)!="infer") return GenericClosure.init;
		return sourceClosure(observationOperand(infer.arg),env);
	}

	private string afterObservedAssignment(Expression lhs,Expression rhs,AAssignExp.Replacement[] changes,
			Env before,Env after,Fallthrough next){
		auto id=cast(Identifier)lhs;
		if(id is null) return next(after);
		auto key=splitValue(destination(id,changes),after);
		auto chart=inferredSource(rhs,before);
		if(chart.function_ && key){
			auto previous=inferredSources.get(key,GenericClosure.init);
			scope(exit){
				if(previous.function_) inferredSources[key]=previous;
				else inferredSources.remove(key);
			}
			chart.captured=chart.captured.dup;
			inferredSources[key]=chart;
			return next(after);
		}
		auto type=isNumericTy(rhs.type);
		if(!type || type>NumericType.ℝ) return next(after);
		auto source=observedScalar(rhs,before);
		if(!source.term) return next(after);
		return withObservedFacts(key,SignFacts(source.nonnegative,source.nonzero),after,next);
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

	private Scalar observedScalar(Expression e, Env env, Declaration axis=null, string x=null){
		e=observationOperand(e);
		if(auto a=cast(TypeAnnotationExp)e){
			if(isNumericTy(e.type)<isNumericTy(a.e.type)) return Scalar.init;
			return observedScalar(a.e,env,axis,x);
		}
		if(auto n=e.asIntegerConstant())
			return Scalar(text("(",n.get(),":ℝ)"),true,false,false,true,Rational(n.get(),BigInt(1)));
		if(auto l=cast(LiteralExp)e) if(auto q=l.asRationalConstant()){
			auto parts=q.get();
			auto exponent=parts[3];
			if(exponent < -4096 || exponent > 4096) return Scalar.init;
			auto n=parts[0], d=parts[1];
			auto factor=BigInt(parts[2])^^(exponent<0?-exponent:exponent);
			if(exponent<0) d*=factor; else n*=factor;
			return Scalar("("~l.lit.str~":ℝ)",true,false,false,true,Rational(n,d));
		}
		if(auto id=cast(Identifier)e){
			if(axis && id.meaning && (id.meaning is axis || id.meaning.isSplitFrom(axis))) return Scalar(x,false,true,false,true,Rational(0),Rational(1));
			auto t=isNumericTy(e.type);
			if(t!=NumericType.none && t<=NumericType.ℝ)
				if(auto v=trivial(e,env)){
					auto result=Scalar(coerceValue(v,e.type,ℝ(),env),false,false,true,true);
					result.sign=observedFacts.get(v,SignFacts.init);
					result.fixedInputs=(v in fixedInputs) !is null;
					if(t<=NumericType.ℕt) result.sign.nonnegative=true;
					return result;
				}
			return Scalar.init;
		}
		if(auto field=cast(FieldExp)e){
			auto member=cast(VarDecl)field.f.meaning;
			if(!member || !recordOf(field.e.type) || !isNumericTy(e.type) || isNumericTy(e.type)>NumericType.ℝ)
				return Scalar.init;
			string v;
			if(activeConstructor && isReceiver(field.e,activeConstructor.thisVar)){
				if(auto init=member in env) v=*init;
			}else if(auto receiver=trivial(field.e,env))
				v=text("get(",receiver,",",fieldNumber(field),")");
			if(!v) return Scalar.init;
			auto result=Scalar(coerceValue(v,e.type,ℝ(),env),false,false,true,true);
			result.sign=observedFacts.get(v,SignFacts.init);
			if(isNumericTy(e.type)<=NumericType.ℕt) result.sign.nonnegative=true;
			return result;
		}
		if(auto u=cast(UMinusExp)e){
			auto a=observedScalar(u.e,env,axis,x);
			if(a.term){
				a.term="(-"~a.term~")";
				a.sign.nonnegative=false;
				a.value= -a.value; a.slope= -a.slope;
			}
			return a;
		}
		auto b=cast(ABinaryExp)e;
		if(!b) return Scalar.init;
		auto l=observedScalar(b.e1,env,axis,x), r=observedScalar(b.e2,env,axis,x);
		if(!l.term || !r.term) return Scalar.init;
		Scalar v;
		v.constant=l.constant && r.constant;
		v.axis=l.axis || r.axis;
		v.ambient=l.ambient || r.ambient;
		v.fixedInputs=(l.fixedInputs || r.fixedInputs) &&
			(!l.ambient || l.fixedInputs) && (!r.ambient || r.fixedInputs);
		string op;
		if(cast(AddExp)b || cast(SubExp)b){
			bool plus=!!cast(AddExp)b;
			op=plus?"+":"-";
			v.affine=l.affine && r.affine;
			v.value=plus?l.value+r.value:l.value-r.value;
			v.slope=plus?l.slope+r.slope:l.slope-r.slope;
			v.sign.nonnegative=plus && l.nonnegative && r.nonnegative;
			v.sign.nonzero=v.sign.nonnegative && (l.nonzero || r.nonzero);
		}else if(cast(MulExp)b){
			op="*";
			v.value=l.value*r.value;
			v.affine=!v.axis || (l.affine && r.constant) || (l.constant && r.affine);
			v.slope=l.slope*r.value+l.value*r.slope;
			v.sign=SignFacts(l.nonnegative && r.nonnegative,l.nonzero && r.nonzero);
		}else if(cast(DivExp)b && r.nonzero){
			op="/";
			v.affine=!v.axis || (r.constant && l.affine);
			if(r.constant){ v.slope=l.slope/r.value; v.value=l.value/r.value; }
			v.sign=SignFacts(l.nonnegative && r.nonnegative,l.nonzero);
		}else if(cast(PowExp)b && r.constant && (l.positive || (r.value.integral && r.value>Rational(0)))){
			if(r.value.one) return l;
			v.affine=!v.axis; v.constant=false;
			if(!v.axis) v.ambient=true; // unknown intercept in the affine-endpoint test
			v.sign=SignFacts(l.nonnegative || (r.value.integral && r.value.numerator%2==0),l.nonzero);
			v.term="("~l.term~"^("~r.value.toString~"))";
			return v;
		}else return Scalar.init;
		v.term="("~l.term~op~r.term~")";
		return v;
	}

	private struct Coordinate {
		ContinuousLaw law;
		string valid; // a checked source precondition, when still required
		string regular; // degenerate Dirac is proved away from this observation
	}

	private static Token continuousKind(CallExp c){
		switch(isPreludeCall(c)){
		case "uniform": return Token.uniform;
		case "gauss": return Token.gauss;
		case "laplace": return Token.laplace;
		case "exponential": return Token.exponential;
		default: return Token.none;
		}
	}

	private Coordinate observationCoordinate(Expression e,Env env,Scalar target){
		auto c=cast(CallExp)observationOperand(e);
		auto kind=continuousKind(c);
		if(kind==Token.none) return Coordinate.init;
		auto tuple=cast(TupleExp)c.arg;
		auto args=tuple?tuple.e:[c.arg];
		if(args.length!=(kind==Token.exponential?1:2)) return Coordinate.init;
		auto a=observedScalar(args[0],env);
		auto b=args.length==2?observedScalar(args[1],env):Scalar.init;
		if(!a.term || (args.length==2 && !b.term)) return Coordinate.init;
		Coordinate coord;
		// Literal parameters denote exact rationals. Keep a single typed
		// coefficient in a structural kernel, including for a singular draw.
		if(structural){
			if(a.constant) a.term="("~a.value.toString~":ℝ)";
			if(b.constant) b.term="("~b.value.toString~":ℝ)";
		}
		coord.law=ContinuousLaw(kind,"("~a.term~")","("~b.term~")");
		if(kind==Token.exponential){
			if(!a.positive) coord.valid="0<"~a.term;
			return coord;
		}
		if(kind!=Token.uniform){
			if(b.positive || (structural && b.constant && b.value.zero && !target.term)) return coord;
			if(!a.constant || !target.constant || a.value==target.value) return Coordinate.init;
			// At zero variance/scale the atom is at the fixed mean. This
			// observation misses it; a negative parameter still faults.
			if(!b.nonnegative) coord.valid="0≤"~b.term;
			if(!b.nonzero) coord.regular=b.term~"≠0";
			return coord;
		}
		if(a.constant && b.constant)
			return a.value<b.value || structural && !target.term && a.value==b.value ? coord : Coordinate.init;

		// Affine endpoints in one shared parameter may coincide, e.g.
		// uniform(x,2*x). At their intersection the sampler emits an atom.
		// We can drop that fibre only after proving the observation misses it.
		Declaration param;
		foreach(arg;args) foreach(id;arg.freeIdentifiers){
			if(!param) param=id.meaning;
			if(param !is id.meaning) return Coordinate.init;
		}
		if(!param) return Coordinate.init;
		auto l=observedScalar(args[0],env,param,"0"), r=observedScalar(args[1],env,param,"0");
		if(!l.affine || !r.affine || l.ambient || r.ambient) return Coordinate.init;
		auto slope=r.slope-l.slope;
		if(slope.zero) return l.value<r.value?coord:Coordinate.init;
		auto atom=l.value+l.slope*((l.value-r.value)/slope);
		if(!target.constant || target.value==atom) return Coordinate.init;
		coord.valid=a.term~"≤"~b.term;
		coord.regular=a.term~"≠"~b.term;
		return coord;
	}

	// The same domain certificate discharges the sampler's own prelude
	// assertion. This keeps a proven regular prior free of error markers.
	private string certifiedContinuousSampler(CallExp c,Env env){
		import qsymspecial : SpecialLaw;
		auto name=isPreludeCall(c);
		if(SpecialLaw.arity(name)){
			auto tuple=cast(TupleExp)c.arg;
			Rational[] parameters;
			foreach(arg;tuple?tuple.e:[c.arg]){
				auto v=observedScalar(arg,env);
				if(!v.constant) return null;
				parameters~=v.value;
			}
			auto law=SpecialLaw.checked(name,parameters);
			if(!law.kind.length || law.singular) return null;
			return liftRaw(law.distribution,"ℝ");
		}
		auto coord=observationCoordinate(c,env,Scalar.init);
		if(coord.law.kind==Token.none || coord.valid || coord.regular) return null;
		return liftRaw(coord.law.distribution(fresh()),"ℝ");
	}

	private string conditioned(Coordinate c,string result){
		if(c.regular) result="(if "~c.regular~" then "~result~" else "~reject(answerType)~")";
		if(c.valid && !noCheck) result="(if "~c.valid~" then "~result~" else "~fault(answerType)~")";
		return result;
	}

	private string weightedRoot(ContinuousLaw law,string y,string continuation){
		auto w=law.weight(y);
		auto active=law.support(y);
		if(active!="true") w="["~active~"]*"~w;
		return "scaleD("~w~","~continuation~")";
	}

	private string likelihood(Coordinate c,string y,string continuation){
		return conditioned(c,weightedRoot(c.law,y,continuation));
	}

	private bool supportedSelector(Expression e,Env env){
		e=observationOperand(e);
		if(cast(Identifier)e || cast(LiteralExp)e) return true;
		if(auto b=cast(ABinaryExp)e){
			if(cast(AndThenExp)b || cast(OrElseExp)b || cast(AndExp)b || cast(OrExp)b)
				return supportedSelector(b.e1,env) && supportedSelector(b.e2,env);
			if(cast(LeExp)b || cast(GeExp)b || cast(LtExp)b || cast(GtExp)b || cast(EqExp)b || cast(NeqExp)b)
				return !!observedScalar(b.e1,env).term && !!observedScalar(b.e2,env).term;
		}
		if(auto c=cast(CallExp)e){
			auto builtin=isPreludeCall(c);
			return (builtin=="flip" || builtin=="bernoulli") && !!observedScalar(c.arg,env).term;
		}
		return false;
	}

	// Invert one affine operation around a fresh draw. Applying the
	// Jacobian to the successful continuation leaves sampler errors intact.
	private string affineLikelihood(Expression source,Scalar target,Env env,string delegate() resume){
		if(auto neg=cast(UMinusExp)source){
			target.term="(-"~target.term~")"; target.value= -target.value;
			return scoreObservation(neg.e,target,env,resume);
		}
		auto b=cast(ABinaryExp)source;
		if(!b || (!cast(AddExp)b && !cast(SubExp)b && !cast(MulExp)b && !cast(DivExp)b)) return null;
		auto offset=observedScalar(b.e1,env);
		bool left=!offset.term;
		if(left) offset=observedScalar(b.e2,env);
		if(!offset.term){
			// A computed center runs before additive noise. Its kernel may
			// fail, diverge or sample; condition only its successful values.
			// Preserve caller-state writes by leaving mutable calls to the
			// stateful expression translator.
			auto center=cast(CallExp)observationOperand(b.e1);
			if((!cast(AddExp)b && !cast(SubExp)b) || !center || hasReceiverCall(center)) return null;
			auto name=cast(Identifier)center.e;
			if(!name || !cast(FunTy)name.type) return null;
			if(containsInScope(center.arg,(a)=>!!cast(AAssignExp)a)) return null;
			auto value=fresh();
			auto shifted=cast(AddExp)b?"("~target.term~"-"~value~")":"("~value~"-"~target.term~")";
			auto scored=scoreObservation(b.e2,Scalar(shifted),env,resume);
			if(!scored) return null;
			return sequence(exprAs(b.e1,ℝ(),env),"ℝ",answerType,(_)=>scored,value);
		}
		auto sample=left?b.e1:b.e2;
		Scalar root;
		root.constant=target.constant && offset.constant;
		string jac;
		if(cast(AddExp)b){
			root.term="("~target.term~"-"~offset.term~")";
			root.value=target.value-offset.value;
		}else if(cast(SubExp)b){
			root.term=left?"("~target.term~"+"~offset.term~")":"("~offset.term~"-"~target.term~")";
			root.value=left?target.value+offset.value:offset.value-target.value;
		}else if(!offset.nonzero) return null;
		else if(cast(MulExp)b){
			root.term="("~target.term~"/"~offset.term~")";
			if(root.constant) root.value=target.value/offset.value;
			jac="1/abs("~offset.term~")";
		}else{
			if(!left) return null;
			root.term="("~target.term~"*"~offset.term~")";
			root.value=target.value*offset.value;
			jac="abs("~offset.term~")";
		}
		return scoreObservation(sample,root,env,()=>jac?"scaleD("~jac~","~resume()~")":resume());
	}

	private bool[FunctionDef] scoringFunctions;

	private struct FilteredSource {
		Expression draw;
		DefineExp binding;
		Expression[] filters;
	}

	private FilteredSource filterSource(FunctionDef fd){
		if(!fd || fd.ret !is ℝ() || !fd.body_ || !fd.body_.s.length) return FilteredSource.init;
		auto stmts=fd.body_.s;
		auto ret=cast(ReturnExp)unscopedStatement(stmts[$-1]);
		if(!ret) return FilteredSource.init;
		if(stmts.length==1) return FilteredSource(ret.e);
		auto draw=cast(DefineExp)unscopedStatement(stmts[0]);
		if(!draw || draw.e1.type !is ℝ() || !mappedIdentifier(ret.e,draw)) return FilteredSource.init;
		auto row=FilteredSource(draw.e2,draw);
		foreach(stmt;stmts[1..$-1]){
			auto guard=cast(ObserveExp)unscopedStatement(stmt);
			if(!guard) return FilteredSource.init;
			row.filters~=guard.e;
		}
		return row;
	}

	private string filterPredicate(FilteredSource row,string x,Env env){
		if(!row.filters.length) return "true";
		auto state=env.dup, draw=row.binding;
		auto id=cast(Identifier)draw.e1;
		state[destination(id,draw.replacements)]=x;
		string[] bounds;
		foreach(filter;row.filters){
			auto pred=normalizationTest(filter,state);
			if(!pred) return null;
			bounds~=pred;
		}
		return bounds.join("∧");
	}

	// Conditioning a filtered sample uses the original filter before entering
	// the continuation. An excluded target has no retained visit.
	private string filteredBody(FunctionDef fd,Scalar target,Env local){
		auto row=filterSource(fd);
		if(!row.draw || fd in scoringFunctions) return null;
		auto pred=filterPredicate(row,target.term,local);
		if(!pred) return null;
		scoringFunctions[fd]=true;
		scope(exit) scoringFunctions.remove(fd);
		return scoreObservation(row.draw,target,local,()=>pred=="true"?point("()"):
			"(if "~pred~" then "~point("()")~" else "~reject("Unit")~")");
	}

	private string filteredEvidence(Expression e,Scalar target,Env env){
		auto call=cast(CallExp)observationOperand(e);
		if(!call || call.isSquare || hasReceiverCall(call.arg)) return null;
		auto name=cast(Identifier)call.e;
		auto fd=name?cast(FunctionDef)name.meaning:null;
		if(!fd || !fd.isToplevelDeclaration || fd.ret !is ℝ()) return null;
		auto arg=fresh();
		auto tuple=cast(TupleExp)call.arg;
		auto actual=fd.isTuple && tuple?tuple.e:[call.arg];
		Env local;
		foreach(i,p;fd.params) local[p]=fd.isTuple && fd.params.length==1?
			"get("~arg~",0)":argAt(arg,i,fd.params.length);
		string evidence(size_t i){
			if(i==fd.params.length || actual.length!=fd.params.length) return filteredBody(fd,target,local);
			auto v=observedScalar(actual[i],env);
			if(!v.term) return evidence(i+1);
			return withObservedFacts(local[fd.params[i]],SignFacts(v.nonnegative,v.nonzero),local,(_)=>evidence(i+1));
		}
		auto scored=evidence(0);
		if(!scored) return null;
		return sequence(exprAs(call.arg,fd.ftype.dom,env),typeName(fd.ftype.dom,env),"Unit",(_)=>scored,arg);
	}

	private string normalizationTest(Expression e,Env env){
		e=observationOperand(e);
		auto b=cast(ABinaryExp)e;
		if(!b) return e.type is Bool()?trivial(e,env):null;
		if(cast(AndThenExp)b || cast(AndExp)b || cast(OrElseExp)b || cast(OrExp)b){
			auto l=normalizationTest(b.e1,env), r=normalizationTest(b.e2,env);
			if(!l || !r) return null;
			return "("~l~(cast(AndThenExp)b || cast(AndExp)b?"∧":"∨")~r~")";
		}
		auto l=observedScalar(b.e1,env), r=observedScalar(b.e2,env);
		if(!l.term || !r.term) return null;
		string op;
		if(cast(LtExp)b) op="<"; else if(cast(LeExp)b) op="≤";
		else if(cast(GtExp)b) op=">"; else if(cast(GeExp)b) op="≥";
		else if(cast(EqExp)b) op="="; else if(cast(NeqExp)b) op="≠"; else return null;
		return "("~l.term~op~r.term~")";
	}

	// Project the callback's mass and failures before conditioning. For a
	// finite source choice the selector runs once in its original environment.
	private string priorEvidence(Expression e,string x,string predicate,Env env,ref bool mayFail){
		auto choice=cast(IteExp)observationOperand(e);
		if(choice){
			if(!choice.then || !choice.othw || choice.then.s.length!=1 || choice.othw.s.length!=1 ||
				!supportedSelector(choice.cond,env)) return null;
			mayFail=true;
			auto yes=priorEvidence(choice.then.s[0],x,predicate,enterBlock(choice.then,env),mayFail);
			auto no=priorEvidence(choice.othw.s[0],x,predicate,enterBlock(choice.othw,env),mayFail);
			if(!yes || !no) return null;
			return bindValue(choice.cond,env,(string c)=>"(if "~c~" then "~yes~" else "~no~")");
		}
		auto coord=observationCoordinate(e,env,Scalar.init);
		if(coord.law.kind==Token.none) return null;
		auto d=coord.law.distribution(fresh());
		if(predicate!="true") d="weightD(λ("~x~":ℝ).["~predicate~"],"~d~")";
		auto prior="scaleD(massD("~d~"),"~point("()")~")";
		if(!noCheck && coord.valid){
			mayFail=true;
			prior="(if "~coord.valid~" then "~prior~" else "~fault("Unit")~")";
		}
		return prior;
	}

	// sample(infer(f)) normalizes f by its complete mass. The checked
	// prelude also samples an assertion with the normalized error mass. Keep
	// both sides of that draw and score only the successful callback fibre.
	private string inferredEvidence(Expression e,Scalar target,Env env){
		auto call=cast(CallExp)observationOperand(e);
		if(!call || inferenceName(call,env)!="sample") return null;
		auto closure=inferredSource(call.arg,env);
		auto fd=closure.function_;
		if(!fd || fd.params.length || fd.ret !is ℝ()) return null;
		auto local=enterBlock(fd.body_,closure.captured);
		auto evidence=filteredBody(fd,target,local);
		if(!evidence) return null;
		auto row=filterSource(fd);
		auto x=fresh(), d=fresh(), mass=fresh();
		auto pred=filterPredicate(row,x,local);
		bool mayFail;
		auto prior=pred?priorEvidence(row.draw,x,pred,local,mayFail):null;
		auto result="scaleD(1/"~mass~","~evidence~")";
		if(!noCheck){
			auto failure=fault("Unit");
			if(prior && !mayFail) result="addD("~result~",scaleD(0,"~failure~"))";
			else{
				auto err=fresh();
				auto score="scaleD(1/(1-"~err~"),scaleD(1/"~mass~","~successPart(evidence,"Unit")~"))";
				auto errors=errorMass("scaleD(1/"~mass~","~d~")",prior?"Unit":"ℝ");
				result="(λ("~err~":ℝ).addD(scaleD(1-"~err~","~liftRaw(score,"Unit")~
					"),scaleD("~err~","~failure~")))("~errors~")";
			}
			result="(if "~mass~"≠0 then "~result~" else "~failure~")";
		}
		if(prior && !mayFail) return "(λ("~mass~":ℝ)."~result~")(massD("~prior~"))";
		auto source=prior?prior:"("~functionValue(fd,closure.captured)~")(())";
		return "(λ("~d~":"~kernelType(prior?"Unit":"ℝ")~").(λ("~mass~":ℝ)."~result~")(massD("~d~")))("~source~")";
	}

	// Score the choice in its original state. Using a unit-valued kernel
	// shares the continuation and propagates a failed branch assertion.
	private string scoreAlternatives(Expression e,Scalar target,Env env){
		e=observationOperand(e);
		auto coord=observationCoordinate(e,env,target);
		if(coord.law.kind!=Token.none) return likelihood(coord,target.term,point("()"));
		auto value=observedScalar(e,env);
		if(value.constant && target.constant && value.value!=target.value) return reject("Unit");
		if(auto d=inferredEvidence(e,target,env)) return d;
		if(auto d=filteredEvidence(e,target,env)) return d;
		if(auto d=affineLikelihood(e,target,env,()=>point("()"))) return d;
		auto choice=cast(IteExp)e;
		if(!choice || !choice.then || !choice.othw ||
				choice.then.s.length!=1 || choice.othw.s.length!=1) return null;
		// Branches have no outgoing assignments. An expression with a
		// mutating receiver in the selector needs a state-valued fibre.
		if(!supportedSelector(choice.cond,env)) return null;
		auto yes=scoreAlternatives(choice.then.s[0],target,enterBlock(choice.then,env));
		auto no=scoreAlternatives(choice.othw.s[0],target,enterBlock(choice.othw,env));
		if(!yes || !no) return null;
		return bindValue(choice.cond,env,(string c)=>"(if "~c~" then "~yes~" else "~no~")");
	}

	private string scoreObservation(Expression source,Scalar target,Env env,string delegate() resume){
		auto coord=observationCoordinate(source,env,target);
		if(coord.law.kind!=Token.none) return likelihood(coord,target.term,resume());
		source=observationOperand(source);
		if(!cast(IteExp)source && !cast(CallExp)source) return affineLikelihood(source,target,env,resume);
		auto outer=answerType;
		string evidence;
		{
			answerType="Unit";
			scope(exit) answerType=outer;
			evidence=scoreAlternatives(source,target,env);
		}
		if(!evidence) return null;
		return sequence(evidence,"Unit",outer,(string _)=>resume());
	}

	// An array lookup has no stochastic or mutable effects, but a bounds
	// failure occurs after the draw. On this path, keep the whole source
	// distribution and propagate the error once per successful sample.
	private string indexedObservation(Expression draw,Expression lookup,Env env,
			string delegate(string) resume,Declaration sourceVariable=null){
		auto index=cast(IndexExp)observationOperand(lookup);
		if(!index) return null;
		auto array=cast(Identifier)observationOperand(index.e);
		if(array is null || array.meaning is null || !splitValue(array.meaning,env)) return null;
		if(!observedScalar(index.a,env).term) return null;
		if(sourceVariable) foreach(id;lookup.freeIdentifiers)
			if(id.meaning && id.meaning.canonicalSource is sourceVariable.canonicalSource) return null;

		auto coord=observationCoordinate(draw,env,Scalar.init);
		return independentTarget(coord,draw,lookup,env,(string _,string x)=>resume(x));
	}

	private string independentTarget(Coordinate coord,Expression draw,Expression target,Env env,
			string delegate(string,string) resume){
		auto y=fresh(), x=coerceValue(y,target.type,ℝ(),env);
		bool direct=coord.law.kind!=Token.none;
		auto score=direct?weightedRoot(coord.law,x,resume(y,x)):
			scoreObservation(draw,Scalar(x),env,()=>resume(y,x));
		if(!score) return null;
		auto source=expr(target,env), ty=typeName(target.type,env);
		auto success="λ("~y~":"~ty~")."~score;
		if(!tagged) return conditioned(coord,"bindD("~source~","~success~")");
		auto mark=fresh(), sample=fresh();
		auto error=direct?
			"bindD("~coord.law.distribution(sample)~",λ("~sample~":ℝ)."~fault(answerType)~")":
			sequence(exprAs(draw,ℝ(),env),"ℝ",answerType,(_)=>fault(answerType));
		auto scored="bindD("~source~",λ("~mark~":Distribution("~ty~")).(if massD("~mark~")=0 then "~error~
			" else bindD("~mark~","~success~")))";
		return conditioned(coord,scored);
	}

	// In (a*x+b)/s=t, the denominator is part of the earlier state.
	// At s=0 the source division faults after the draw; elsewhere the
	// affine inverse has derivative s/a. The two paths must keep their
	// different weights even when the state has an atom at zero.
	private string quotientFibre(Expression map,Scalar target,Declaration axis,Expression draw,
			Env env,string delegate(string) resume){
		auto q=cast(DivExp)observationOperand(map);
		if(!q || !target.term || target.axis) return null;
		auto denom=observedScalar(q.e2,env,axis,"_");
		if(!denom.term || denom.axis || (denom.constant && denom.nonzero)) return null;
		auto numerator=observedScalar(q.e1,env,axis,"(0:ℝ)");
		if(!numerator.term || !numerator.affine || numerator.slope.zero) return null;
		auto coord=observationCoordinate(draw,env,Scalar.init);
		if(coord.law.kind==Token.none) return null;
		auto x=fresh(), a=numerator.slope.toString;
		auto root="(("~target.term~"*"~denom.term~"-"~numerator.term~")/("~a~"))";
		auto jac="abs("~denom.term~")/abs(("~a~":ℝ))";
		auto branch=weightedRoot(coord.law,x,"scaleD("~jac~","~resume(x)~")");
		auto result="(λ("~x~":ℝ)."~branch~")("~root~")";
		if(!denom.nonzero){
			auto failed="bindD("~coord.law.distribution(x)~",λ("~x~":ℝ)."~fault(answerType)~")";
			result="(if "~denom.term~"≠0 then "~result~" else "~failed~")";
		}
		return conditioned(coord,result);
	}

	// A fractional linear map with nonzero determinant has at most one
	// inverse point. Its PSI division guard is discharged only if the
	// sampler's pointwise support excludes the pole, including endpoints.
	private string fractionalFibre(Expression map,Scalar target,Declaration axis,Expression draw,
			Env env,string delegate(string) resume){
		auto fraction=cast(DivExp)observationOperand(map);
		if(!fraction || !target.term || target.axis) return null;
		auto top=observedScalar(fraction.e1,env,axis,"_"), bottom=observedScalar(fraction.e2,env,axis,"_");
		if(!top.term || !bottom.term || !top.affine || !bottom.affine ||
				top.ambient || bottom.ambient || bottom.slope.zero) return null;
		auto determinant=top.slope*bottom.value-top.value*bottom.slope;
		if(determinant.zero) return null;
		if(determinant<Rational(0)) determinant= -determinant;
		auto sampler=cast(CallExp)observationOperand(draw);
		auto kind=continuousKind(sampler);
		auto pole= -bottom.value/bottom.slope;
		if(kind==Token.uniform){
			auto args=cast(TupleExp)sampler.arg;
			if(!args || args.e.length!=2) return null;
			auto lo=observedScalar(args.e[0],env), hi=observedScalar(args.e[1],env);
			if(!lo.constant || !hi.constant || (lo.value<=pole && pole<=hi.value)) return null;
		}else if(kind!=Token.exponential || pole>=Rational(0)) return null;
		auto coord=observationCoordinate(draw,env,Scalar.init);
		if(coord.law.kind==Token.none) return null;
		auto asymptote=top.slope/bottom.slope;
		if(target.constant){
			if(target.value==asymptote) return conditioned(coord,reject(answerType));
			auto factor=top.slope-target.value*bottom.slope;
			auto inverse=(target.value*bottom.value-top.value)/factor;
			auto jac=determinant/(factor*factor);
			auto z="("~inverse.toString~":ℝ)";
			return likelihood(coord,z,"scaleD("~jac.toString~","~resume(z)~")");
		}
		auto factor="("~top.slope.toString~"-"~target.term~"*("~bottom.slope.toString~"))";
		auto inverse="(("~target.term~"*("~bottom.value.toString~")-("~top.value.toString~"))/"~factor~")";
		auto z=fresh();
		auto posterior=weightedRoot(coord.law,z,"scaleD("~determinant.toString~"/"~factor~"^2,"~resume(z)~")");
		return conditioned(coord,"(if "~target.term~"=("~asymptote.toString~":ℝ) then "~reject(answerType)~
			" else (λ("~z~":ℝ)."~posterior~")("~inverse~"))");
	}

	// A regular target avoids both one-sided images of the switching point.
	// Enumerate the actual inverse points in sorted order. A candidate on
	// the wrong side is not a preimage and must not run its continuation.
	private string piecewiseFibre(IteExp choice,Scalar target,Declaration axis,Expression draw,
			Env env,string delegate(string) resume){
		if(!target.constant || !choice.then || !choice.othw ||
				choice.then.s.length!=1 || choice.othw.s.length!=1) return null;
		auto cmp=cast(ABinaryExp)observationOperand(choice.cond);
		if(!cmp || (!cast(LtExp)cmp && !cast(LeExp)cmp && !cast(GtExp)cmp && !cast(GeExp)cmp)) return null;
		auto l=observedScalar(cmp.e1,env,axis,"_"), r=observedScalar(cmp.e2,env,axis,"_");
		if(!l.term || !r.term || !l.affine || !r.affine || l.ambient || r.ambient) return null;
		auto slope=l.slope-r.slope, offset=l.value-r.value;
		if(slope.zero) return null;
		auto seam= -offset/slope;
		struct Root { Rational x, jac; }
		Root[] roots;
		foreach(i,branch;[choice.then,choice.othw]){
			auto f=observedScalar(branch.s[0],enterBlock(branch,env),axis,"_");
			if(!f.term || !f.affine || f.ambient || f.value+f.slope*seam==target.value) return null;
			if(f.slope.zero) continue;
			auto z=(target.value-f.value)/f.slope;
			auto positive=offset+slope*z>Rational(0);
			bool yes=(cast(GtExp)cmp || cast(GeExp)cmp)?positive:!positive;
			if(yes!=(i==0)) continue;
			auto jac=(f.slope<Rational(0)?-f.slope:f.slope).inverse;
			roots~=Root(z,jac);
		}
		auto coord=observationCoordinate(draw,env,Scalar.init);
		if(coord.law.kind==Token.none) return null;
		import std.algorithm : sort;
		roots.sort!((a,b)=>a.x<b.x);
		string result;
		foreach(root;roots){
			auto z="("~root.x.toString~":ℝ)";
			auto term=weightedRoot(coord.law,z,resume(z));
			if(!root.jac.one) term="scaleD("~root.jac.toString~","~term~")";
			result=result?"addD("~result~","~term~")":term;
		}
		return conditioned(coord,result?result:reject(answerType));
	}

	// If the guard depends only on the incoming state, each state selects
	// one fibre. A guard depending on the fresh coordinate instead partitions
	// the coordinate itself and must use the piecewise inverse rule.
	private string conditionalFibre(IteExp choice,Expression target,DefineExp binding,
			Declaration axis,Env env,Fallthrough next){
		auto selector=observationOperand(choice.cond);
		bool priorOnly=!cast(CallExp)selector && supportedSelector(selector,env);
		foreach(id;selector.freeIdentifiers)
			if(id.meaning && id.meaning.canonicalSource is axis.canonicalSource) priorOnly=false;
		if(!priorOnly || !choice.then || !choice.othw || choice.then.s.length!=1 || choice.othw.s.length!=1)
			return null;
		string branch(CompoundExp body){
			auto condition=new CObserveExp(body.s[0],target);
			return observedAssignment(binding,condition,enterBlock(body,env),next);
		}
		auto yes=branch(choice.then);
		if(!yes) return null;
		auto no=branch(choice.othw);
		if(!no) return null;
		return bindValue(selector,env,(string c)=>"(if "~c~" then "~yes~" else "~no~")");
	}

	// A positive integral power of a nonconstant affine line has no critical
	// value except possibly zero. Its intercept and the nonzero target can
	// therefore depend on the incoming state without a singular fibre.
	private bool regularPower(Expression map,Scalar target,Declaration axis,Env env){
		if(target.axis || !target.nonzero) return false;
		auto power=cast(PowExp)observationOperand(map);
		if(!power) return false;
		auto base=observedScalar(power.e1,env,axis,"_"), exponent=observedScalar(power.e2,env);
		return base.term && base.affine && !base.slope.zero && exponent.constant &&
			exponent.value.integral && exponent.value>Rational(0);
	}

	// For independent continuous X,Y a total map T(X,Y) gives a joint
	// source (T,payload) of mass one. Conditioning the first coordinate
	// leaves X as the outer draw and scores the Y fibre, with its Jacobian.
	// A quotient by X is total almost everywhere since X has no atom at 0.
	private string observedJoint(DefineExp def,CObserveExp o,Env env,Fallthrough next){
		auto call=cast(CallExp)observationOperand(def.e2);
		if(!call || inferenceName(call,env)!="sample") return null;
		auto fd=inferredSource(call.arg,env).function_;
		if(!fd || !fd.isToplevelDeclaration || !fd.body_ || fd.params.length) return null;
		auto pattern=cast(TupleExp)def.e1;
		if(pattern.e.length!=2) return null;
		auto coordinate=cast(Identifier)pattern.e[0], obs=cast(Identifier)o.var;
		if(!coordinate || !obs || !coordinate.meaning || !obs.meaning ||
				coordinate.meaning.canonicalSource !is obs.meaning.canonicalSource) return null;
		auto target=observedScalar(o.val,env);
		if(!target.term || target.axis) return null;

		auto body=fd.body_.s;
		if(body.length!=4) return null;
		auto first=cast(DefineExp)unscopedStatement(body[0]);
		auto second=cast(DefineExp)unscopedStatement(body[1]);
		auto map=cast(DefineExp)unscopedStatement(body[2]);
		auto ret=cast(ReturnExp)unscopedStatement(body[3]);
		auto pair=ret?cast(TupleExp)observationOperand(ret.e):null;
		if(!first || !second || !map || !pair || pair.e.length!=2 ||
				map.e1.type !is ℝ() || !mappedIdentifier(pair.e[0],map)) return null;
		// Require an effect-free projection of the two input coordinates.
		bool projection(Expression e){
			if(mappedIdentifier(e,first) || mappedIdentifier(e,second)) return true;
			auto tuple=cast(TupleExp)observationOperand(e);
			if(!tuple) return false;
			foreach(field;tuple.e) if(!projection(field)) return false;
			return true;
		}
		if(!projection(pair.e[1]) || typeName(pair.e[1].type,env)!=typeName(pattern.e[1].type,env)) return null;
		auto a=cast(Identifier)first.e1, b=cast(Identifier)second.e1;
		if(!a || !b) return null;
		auto outer=observationCoordinate(first.e2,null,Scalar.init);
		auto inner=observationCoordinate(second.e2,null,Scalar.init);
		foreach(coord;[outer,inner]) if(coord.law.kind==Token.none || coord.valid || coord.regular) return null;
		auto local=enterBlock(fd.body_,env.dup);
		auto x=fresh();
		local[destination(a,first.replacements)]=x;
		auto expr=observationOperand(map.e2);
		if(auto div=cast(DivExp)expr) if(mappedIdentifier(div.e2,first)) expr=div.e1;
		auto affine=observedScalar(expr,local,destination(b,second.replacements),"_");
		if(!affine.term || !affine.affine || affine.slope.zero) return null;

		auto scored=observedAssignment(second,new CObserveExp(map.e2,o.val),local,(Env after)=>
			bindValue(pair.e[1],after,(v)=>
				bindPattern(def.e1,"("~target.term~","~v~")",def.e2.type,def.replacements,env,next)));
		if(!scored) return null;
		return "bindD("~outer.law.distribution(fresh())~",λ("~x~":ℝ)."~scored~")";
	}

	// K(s,dy) = w(s,y) 1_P(s,y) dy. Conditioning on h(y)=t
	// restricts the fibre to P before evaluating the weight. This order
	// distinguishes a singularity outside the support from an active one.
	private string observedAssignment(Expression binding,CObserveExp o,Env env,Fallthrough next){
		auto def=cast(DefineExp)binding;
		if(!def) return null;
		if(cast(TupleExp)def.e1) return observedJoint(def,o,env,next);
		auto id=cast(Identifier)def.e1;
		if(!id || id.type !is ℝ()) return null;
		auto dest=destination(id,def.replacements);
		string resume(string z){ return bindPattern(def.e1,z,ℝ(),def.replacements,env,next); }
		foreach(reverse;[false,true]){
			Expression operand=reverse?o.val:o.var, target=reverse?o.var:o.val;
			if(auto choice=cast(IteExp)observationOperand(operand)){
				if(auto d=conditionalFibre(choice,target,def,dest,env,next)) return d;
				return piecewiseFibre(choice,observedScalar(target,env),dest,def.e2,env,&resume);
			}
		}
		auto x=fresh();
		auto l=observedScalar(o.var,env,dest,x), r=observedScalar(o.val,env,dest,x);
		if(auto d=quotientFibre(o.var,r,dest,def.e2,env,&resume)) return d;
		if(auto d=quotientFibre(o.val,l,dest,def.e2,env,&resume)) return d;
		if(!l.term) if(auto d=fractionalFibre(o.var,r,dest,def.e2,env,&resume)) return d;
		if(!r.term) if(auto d=fractionalFibre(o.val,l,dest,def.e2,env,&resume)) return d;
		if(l.term==x && !r.term) return indexedObservation(def.e2,o.val,env,&resume,dest);
		if(r.term==x && !l.term) return indexedObservation(def.e2,o.var,env,&resume,dest);
		if(!l.term || !r.term || (!l.axis && !r.axis)) return null;
		Expression mapped=o.var;
		if(!l.axis){ auto tmp=l; l=r; r=tmp; mapped=o.val; }
		bool identity=l.term==x && !r.axis;
		if(identity) return scoreObservation(def.e2,r,env,()=>resume(r.term));
		auto coord=observationCoordinate(def.e2,env,Scalar.init);
		if(coord.law.kind==Token.none) return null;

		auto fibreMap=l.term, at=r.term;
		auto slope=l.slope;
		if(r.axis){ fibreMap="("~l.term~"-"~r.term~")"; at="(0:ℝ)"; slope=slope-r.slope; }
		bool regular=l.affine && (!r.axis || r.affine) && !slope.zero;
		if(regular){
			auto left=observedScalar(o.var,env,dest,"(0:ℝ)");
			auto right=observedScalar(o.val,env,dest,"(0:ℝ)");
			// Use the original orientation even when the fresh axis occurs
			// only on the right of the equality.
			auto derivative=left.slope-right.slope;
			auto root="(("~right.term~"-"~left.term~")/("~derivative.toString~"))";
			auto jac=(derivative<Rational(0)?-derivative:derivative).inverse;
			auto value=fresh();
			auto result=weightedRoot(coord.law,value,resume(value));
			if(!jac.one) result="scaleD("~jac.toString~","~result~")";
			result=conditioned(coord,result);
			return "(λ("~value~":ℝ)."~result~")("~root~")";
		}
		if((l.ambient || r.ambient) && !regularPower(mapped,r,dest,env)){
			if((l.ambient && !l.fixedInputs) || (r.ambient && !r.fixedInputs)) return null;
			usedFixedInputs=true;
		}
		auto mask="λ("~x~":ℝ).("~coord.law.support(x)~")";
		auto map="λ("~x~":ℝ)."~fibreMap;
		auto fibre="(maskedGraphD("~mask~","~map~"))("~at~")";
		auto kernel="weightD(λ("~x~":ℝ)."~coord.law.weight(x)~","~fibre~")";
		return conditioned(coord,"bindD("~kernel~",λ("~x~":ℝ)."~resume(x)~")");
	}

	private bool[FunctionDef] activeObservationHelpers;

	// A leading observation on a formal parameter needs its caller's incoming
	// joint. Retain the declaration's identity through PSI's variable splits.
	private FunctionDef observationHelper(CallExp call,out Expression observedValue){
		if(!call || call.isSquare) return null;
		auto name=cast(Identifier)call.e;
		auto fd=name?cast(FunctionDef)name.meaning:null;
		if(!fd || !fd.isToplevelDeclaration || fd.isTuple || fd.params.length!=1 || fd.params[0].vtype !is ℝ() ||
				!fd.body_ || !fd.body_.s.length || fd in activeObservationHelpers) return null;
		auto obs=cast(CObserveExp)unscopedStatement(fd.body_.s[0]);
		if(!obs || hasScopeQuery(fd)) return null;
		foreach(reverse;[false,true]){
			Expression operand=reverse?obs.val:obs.var;
			auto param=cast(Identifier)operand;
			if(param is null || param.meaning is null) continue;
			if(param.meaning.canonicalSource is fd.params[0].canonicalSource){
				observedValue=reverse?obs.var:obs.val;
				return fd;
			}
		}
		return null;
	}

	private string observationSuffix(FunctionDef fd,string target){
		Env inputs;
		inputs[fd.params[0]]=target;
		auto outer=answerType;
		answerType=typeName(fd.ret,inputs);
		scope(exit) answerType=outer;
		activeObservationHelpers[fd]=true;
		scope(exit) activeObservationHelpers.remove(fd);
		return functionBody(fd,inputs,1);
	}

	private string observedFreshArgument(CallExp call,Env env){
		Expression value;
		auto fd=observationHelper(call,value);
		if(!fd) return null;
		auto target=observedScalar(value,null);
		if(!target.constant) return null;
		return scoreObservation(call.arg,target,env,()=>observationSuffix(fd,target.term));
	}

	private static bool mappedIdentifier(Expression e,DefineExp mapping){
		auto id=cast(Identifier)observationOperand(e), lhs=cast(Identifier)mapping.e1;
		return id !is null && lhs !is null && id.meaning && lhs.meaning &&
			id.meaning.canonicalSource is lhs.meaning.canonicalSource;
	}

	// Both names denote the same posterior point, but the second draw keeps
	// its PSI carrier (e.g. an integer, or a rational obtained from one).
	// Check the original sampler before evaluating the independent target.
	private string observedPair(DefineExp first,DefineExp second,Expression other,Env env,Fallthrough next){
		if(!mappedIdentifier(other,first) || first.e1.type !is ℝ()) return null;
		auto target=second.e2;
		auto numeric=isNumericTy(target.type);
		if(!numeric || numeric>NumericType.ℝ || hasReceiverCall(target)) return null;
		if(containsInScope(target,(a)=>!!cast(AAssignExp)a || isScopeQuery(a))) return null;
		foreach(free;target.freeIdentifiers) if(mappedIdentifier(free,first)) return null;
		auto coord=observationCoordinate(first.e2,env,Scalar.init);
		if(coord.law.kind==Token.none) return null;
		return independentTarget(coord,first.e2,target,env,(string y,string x)=>
			bindPattern(first.e1,x,ℝ(),first.replacements,env,(Env after)=>
				bindPattern(second.e1,y,target.type,second.replacements,after,next)));
	}

	private string observedMapping(Expression binding,DefineExp mapping,Expression site,Env env,
			Expression resultType,Fallthrough next){
		auto o=cast(CObserveExp)site;
		if(!o) return observedCall(binding,site,env,resultType,next,mapping);
		Expression target;
		if(mappedIdentifier(o.var,mapping)) target=o.val;
		else if(mappedIdentifier(o.val,mapping)) target=o.var;
		else return null;
		auto draw=cast(DefineExp)binding;
		if(draw) if(auto d=observedPair(draw,mapping,target,env,next)) return d;
		if(mapping.e1.type !is ℝ()) return null;
		auto id=draw?cast(Identifier)draw.e1:null;
		if(!id) return null;
		foreach(free;target.freeIdentifiers) if(mappedIdentifier(free,mapping)) return null;
		if(!observedScalar(target,env,destination(id,draw.replacements),"_").term) return null;
		return observedAssignment(binding,new CObserveExp(mapping.e2,target),env,(Env after){
			auto value=observedScalar(target,after);
			return bindPattern(mapping.e1,value.term,ℝ(),mapping.replacements,after,next);
		});
	}

	private string observedCall(Expression binding,Expression site,Env env,Expression resultType,Fallthrough next,
			DefineExp mapping=null){
		if(updatingMethod || activeConstructor) return null;
		auto ret=cast(ReturnExp)site, def=cast(DefineExp)site;
		if(def && !cast(Identifier)def.e1) return null;
		Expression candidate=site;
		if(ret) candidate=ret.e;
		else if(def) candidate=def.e2;
		auto call=cast(CallExp)candidate;
		Expression value;
		auto fd=observationHelper(call,value);
		if(!fd) return null;
		auto target=observedScalar(value,null);
		if(!target.constant) return null;
		if(mapping && (mapping.e1.type !is ℝ() || !mappedIdentifier(call.arg,mapping))) return null;
		string finish(Env after){
			auto outer=answerType;
			auto suffix=observationSuffix(fd,target.term);
			if(ret && isEqual(fd.ret,resultType,null)) return suffix;
			return sequence(suffix,typeName(fd.ret,after),outer,(string v){
				if(ret) return point(coerceValue(v,fd.ret,resultType,after));
				if(def) return bindPattern(def.e1,v,fd.ret,def.replacements,after,next);
				return next(after);
			});
		}
		return observedAssignment(binding,new CObserveExp(mapping?mapping.e2:call.arg,value),env,(Env after)=>
			mapping?bindPattern(mapping.e1,target.term,ℝ(),mapping.replacements,after,&finish):finish(after));
	}

	private string directObservation(CObserveExp o,Env env,Fallthrough next){
		foreach(swapped;[false,true]){
			auto term=swapped?o.var:o.val;
			auto observed=swapped?o.val:o.var;
			auto target=observedScalar(term,env);
			if(!target.term) continue;
			// Use the same exact literal representation for the data and the
			// sampler parameters in the structural translation.
			if(structural && target.constant) target.term="("~target.value.toString~":ℝ)";
			if(auto d=scoreObservation(observed,target,env,()=>next(env))) return d;
		}
		if(auto d=indexedObservation(o.var,o.val,env,(string _)=>next(env))) return d;
		// The left operand may sample, fail or update a receiver. Evaluate it
		// first, then score a fresh coordinate on the right in that joint
		// state. A left-side error keeps its original mass.
		auto right=observationOperand(o.val);
		if(continuousKind(cast(CallExp)right)==Token.none && !cast(IteExp)right) return null;
		bool available=true;
		auto result=stateValue(o.var,env,(string value,Env after){
			auto target=Scalar(coerceValue(value,o.var.type,ℝ(),after));
			if(auto d=scoreObservation(o.val,target,after,()=>next(after))) return d;
			available=false;
			return reject(answerType);
		});
		return available?result:null;
	}
}
