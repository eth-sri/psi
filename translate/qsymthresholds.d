// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymthresholds;

mixin template QThresholds(){
	import ast.declaration, ast.expression;
	import ast.semantic_ : isPreludeCall;
	import ast.type : isNumericTy, NumericType;
	import qsym.number : BigInt, Rational;

	private struct ThresholdDraw {
		string[] points, weights;
	}

	private ThresholdDraw[CallExp] thresholdDraws;
	private string[][string] thresholdValues;

	// Only closed arithmetic may be erased along with the sampler.
	private bool thresholdConstant(Expression e,out Rational value,Rational[Declaration] captures=null){
		e=observationOperand(e);
		if(!e) return false;
		if(captures.length) if(auto id=cast(Identifier)e){
			for(auto d=id.meaning;d;d=d.splitFrom)
				if(auto q=d in captures){ value=*q; return true; }
			return false;
		}
		if(auto a=cast(TypeAnnotationExp)e){
			auto f=isNumericTy(a.e.type), t=isNumericTy(a.type);
			return f && f<=t && t<=NumericType.ℝ && thresholdConstant(a.e,value,captures);
		}
		if(auto lit=cast(LiteralExp)e){
			auto n=observedScalar(lit,null);
			if(!n.constant || n.value.words>8) return false;
			value=n.value;
			return true;
		}
		if(auto minus=cast(UMinusExp)e){
			if(!thresholdConstant(minus.e,value,captures)) return false;
			value= -value;
			return true;
		}
		auto b=cast(ABinaryExp)e;
		Rational l,r;
		if(!b || !thresholdConstant(b.e1,l,captures) || !thresholdConstant(b.e2,r,captures)) return false;
		if(cast(AddExp)b) value=l+r;
		else if(cast(SubExp)b) value=l-r;
		else if(cast(MulExp)b) value=l*r;
		else if(cast(DivExp)b && !r.zero) value=l/r;
		else return false;
		return value.words<=8;
	}

	private bool uniformBounds(CallExp draw,out Rational lo,out Rational hi){
		if(isPreludeCall(draw)!="uniform") return false;
		auto args=cast(TupleExp)observationOperand(draw.arg);
		return args && args.e.length==2 && thresholdConstant(args.e[0],lo)
			&& thresholdConstant(args.e[1],hi) && lo<hi;
	}

	// Every permitted read depends only on the open interval containing the
	// sample. Its endpoints have zero mass for a nondegenerate uniform. Keep
	// the original binding so repeated reads see the same representative.
	private ThresholdDraw splitUniform(Rational lo,Rational hi,Rational[] cuts){
		import std.algorithm : sort;
		ThresholdDraw law;
		auto a=lo;
		foreach(b;(cuts~hi).sort){
			if(b<=a || b>hi) continue;
			law.points~="("~((a+b)/Rational(2)).toString~":ℝ)";
			law.weights~=((b-a)/(hi-lo)).toString;
			a=b;
		}
		return law;
	}

	private ThresholdDraw[CallExp] sampledThresholds(FunctionDef fd){
		import astopt : trace,deferIntegration;
		if(trace || deferIntegration || sourceStage || fd.context || !fd.body_) return null;
		if(containsInScope(fd.body_,(e)=>!!cast(WhileExp)e || !!cast(RepeatExp)e)) return loopThresholds(fd);
		if(!containsInScope(fd.body_,(e)=>!!cast(IDivExp)e || !!cast(IDivAssignExp)e ||
			isPreludeCall(cast(CallExp)e)=="floor")) return null;

		// floor(x/d) is constant between successive multiples of |d| for
		// either sign of d. Only change a draw if every read of its SSA
		// value uses this grid. In particular, after x div= d, reads of
		// the quotient refer to a new declaration.
		struct Use {
			CallExp draw;
			Rational step;
			bool escapes;
		}
		Use[Declaration] reads;
		Rational[CallExp] grids;
		bool floorRead(Expression input,Expression divisor=null){
			Rational step=Rational(1);
			if(divisor && (!thresholdConstant(divisor,step) || step.zero)) return false;
			if(step<Rational(0)) step= -step;
			input=observationOperand(input);
			if(auto id=cast(Identifier)input) if(auto u=id.meaning in reads){
				if(!u.step.zero && u.step!=step) u.escapes=true;
				u.step=step;
				return true;
			}
			if(auto call=cast(CallExp)input) if(isPreludeCall(call)=="uniform"){
				grids[call]=step;
				return true;
			}
			return false;
		}
		size_t budget=384;
		bool visit(Expression e){
			if(!e || !budget || cast(FunctionDef)e || cast(LambdaExp)e || cast(CObserveExp)e ||
				cast(ForExp)e || isScopeQuery(e)) return false;
			--budget;
			if(auto d=cast(DefineExp)e) if(auto id=cast(Identifier)d.e1){
				auto draw=cast(CallExp)observationOperand(d.e2);
				if(isPreludeCall(draw)=="uniform") reads[destination(id,d.replacements)]=Use(draw);
				return visit(d.e2);
			}
			if(auto b=cast(ABinaryExp)e) if(cast(IDivExp)b || cast(IDivAssignExp)b)
				if(floorRead(b.e1,b.e2)) return true;
			if(auto c=cast(CallExp)e) if(isPreludeCall(c)=="floor"){
				auto arg=observationOperand(c.arg);
				if(auto div=cast(DivExp)arg){
					if(floorRead(div.e1,div.e2)) return true;
				}else if(floorRead(arg)) return true;
			}
			if(auto id=cast(Identifier)e) if(id.meaning && reads.length)
				foreach(d;id.meaning.derivedSequence) if(auto u=d in reads) u.escapes=true;
			foreach(child;e.components) if(!visit(child)) return false;
			return true;
		}
		if(!visit(fd.body_)) return null;
		foreach(ref u;reads) if(!u.escapes && !u.step.zero) grids[u.draw]=u.step;
		ThresholdDraw[CallExp] found;
		foreach(draw,step;grids){
			Rational lo,hi;
			if(!uniformBounds(draw,lo,hi)) continue;
			auto q=lo/step;
			auto i=q.numerator/q.denominator;
			if(!q.integral && q.numerator<0) --i; // truncation to floor
			Rational[] cuts;
			for(auto b=Rational(i+1,BigInt(1))*step; b<hi && cuts.length<maxFiniteAtoms; b=b+step)
				cuts~=b;
			if(cuts.length<maxFiniteAtoms) found[draw]=splitUniform(lo,hi,cuts);
		}
		return found;
	}

	private ThresholdDraw[CallExp] loopThresholds(FunctionDef fd){
		struct Cut {
			Rational value;
			BigInt grid; // Nonzero for a threshold known to belong to (1/grid) ℤ.
		}
		ThresholdDraw[CallExp] found;
		void partition(CallExp draw,Cut[] tests){
			Rational lo,hi;
			if(!tests.length || tests.length>8 || !uniformBounds(draw,lo,hi)) return;
			Rational[] cuts;
			foreach(test;tests){
				if(test.grid==0) cuts~=test.value;
				else for(auto i=lo.numerator*test.grid/lo.denominator;;++i){
					auto cut=Rational(i,test.grid);
					if(cut>=hi) break;
					if(cut>lo) cuts~=cut;
					if(cuts.length>8) return;
				}
				if(cuts.length>8) return;
			}
			found[draw]=splitUniform(lo,hi,cuts);
		}

		// SSA split/merge declarations preserve the source spelling.
		// Conservatively combine all uses of the same name, even in
		// disjoint scopes. Any use as a value disqualifies that name.
		struct Uses {
			bool escapes;
			Cut[] cuts;
			CallExp[] draws;
		}
		Uses[string] names;
		// A changing integer threshold such as 1-i/5 still has only
		// finitely many cuts in the sampled interval. The denominator
		// may overestimate the grid resolution, never underestimate it.
		bool grid(Expression e,out BigInt d){
			e=observationOperand(e);
			if(auto id=cast(Identifier)e){
				auto t=isNumericTy(id.type);
				if(!t || t>NumericType.ℤt) return false;
				names.require(id.name).escapes=true;
				d=1;
				return true;
			}
			Rational n;
			if(thresholdConstant(e,n)){ d=n.denominator; return true; }
			if(auto minus=cast(UMinusExp)e) return grid(minus.e,d);
			auto b=cast(ABinaryExp)e;
			BigInt left,right;
			if(!b || !grid(b.e1,left)) return false;
			if(cast(DivExp)b && thresholdConstant(b.e2,n) && !n.zero)
				right=n.numerator<0?-n.numerator:n.numerator;
			else if((!cast(AddExp)b && !cast(SubExp)b && !cast(MulExp)b) || !grid(b.e2,right)) return false;
			d=left*right;
			return d.uintLength<=8;
		}
		bool comparison(Expression sample,Expression bound){
			auto e=observationOperand(sample);
			auto id=cast(Identifier)e, draw=cast(CallExp)e;
			if(!id && (!draw || isPreludeCall(draw)!="uniform")) return false;
			Cut cut;
			if(!thresholdConstant(bound,cut.value) && !grid(bound,cut.grid)) return false;
			if(id) names.require(id.name).cuts~=cut;
			else partition(draw,[cut]);
			return true;
		}
		size_t budget=384;
		bool visit(Expression e){
			if(!e || !budget || cast(FunctionDef)e || cast(LambdaExp)e || cast(CObserveExp)e || isScopeQuery(e)) return false;
			--budget;
			if(auto b=cast(ABinaryExp)e){
				if(cast(DefineExp)b || cast(AssignExp)b) if(auto id=cast(Identifier)b.e1){
					auto draw=cast(CallExp)observationOperand(b.e2);
					if(draw && isPreludeCall(draw)=="uniform") names.require(id.name).draws~=draw;
					return visit(b.e2);
				}
				if(cast(LeExp)b || cast(GeExp)b || cast(LtExp)b || cast(GtExp)b || cast(EqExp)b || cast(NeqExp)b)
					if(comparison(b.e1,b.e2) || comparison(b.e2,b.e1)) return true;
			}
			if(auto id=cast(Identifier)e) names.require(id.name).escapes=true;
			foreach(child;e.components) if(!visit(child)) return false;
			return true;
		}
		if(!visit(fd.body_)) return null;
		foreach(ref uses;names) if(!uses.escapes)
			foreach(draw;uses.draws) partition(draw,uses.cuts);
		return found;
	}

	private string bindThreshold(ThresholdDraw law,string delegate(string) k){
		// The partition already proves a valid probability measure. Only
		// the continuation can produce an error marker.
		string[] atoms;
		foreach(i,p;law.points) atoms~="scaleD("~law.weights[i]~",δ("~p~"))";
		auto v=fresh();
		thresholdValues[v]=law.points;
		scope(exit) thresholdValues.remove(v);
		return "bindD("~addAtoms(atoms)~",λ("~v~":ℝ)."~k(v)~")";
	}
}
