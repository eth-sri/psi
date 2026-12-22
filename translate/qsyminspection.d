module qsyminspection;

import ast.declaration, ast.expression, ast.type;
import ast.semantic_ : isPreludeCall;
import qsymobserve : unscopedStatement;
import qsym.inspection : InspectionRow, InspectionKind, inspectRows, RowStep, rowStep;
import qsym.number : Rational, BigInt;
import std.conv : text;

// Read normalized probabilities from a finite callback tree. The outer
// computation stays unnormalized, including the weight of every failure.
// Presence-only predicates also admit a global two-row classification.
struct Inspection {
    string term;
    string value, model;
    string marker;
    string[] stages;
    FunctionDef helper;
    bool extended() const { return stages.length != 0; }

    string proof(){
        if(extended) return observationProof();
        return "by\n" ~
            "  have law : source.run = some (" ~ value ~ ") := by\n" ~
            "    unfold source\n" ~
            "    refine (firstInspection _ (" ~ marker ~ " : Distribution.D ℝ) " ~ model ~ " ?_ ?_ ?_).trans ?_\n" ~
            "    · psi_inspection_step\n    · psi_inspection_step\n    · psi_inspection_step\n" ~
            "    · norm_num\n" ~
            "  try unfold successesReal\n  rw [law]\n  rfl";
    }
    string observationProof() {
        auto current=stages[$-1];
        string start="by\n";
        if(helper) {
            auto name=text("«call_",helper.getName,"»");
            start ~= "  have step : ∀ x, ProbeEq (" ~ name ~ " x).run (some " ~ current ~ ".law) := by\n"
                  ~ "    intro x\n    unfold " ~ name ~ "\n";
        } else start ~= "  have step : ProbeEq source.run (some " ~ current ~ ".law) := by\n    unfold source recursive\n";
        start ~= "    refine traceFinite _ _ _ ?_ ?_\n    · psi_trace_step\n";
        foreach(step;stages)
            start ~= "    refine TracePath.next " ~ step ~ " ?_ ?_ ?_\n" ~
                "    · psi_trace_step\n    · psi_trace_increasing\n";
        start ~= "    refine TracePath.done ?_\n    psi_trace_step\n";
        if(helper) start ~=
                 "  simp only [source, PSI.closure, assign, Option.some_bind, sampleChecked, sample]\n" ~
                 "  first\n  | refine ((step _).sample _).trans (ProbeEq.of_eq ?_)\n" ~
                 "  | refine ((ProbeEq.underChecked step _).sample _).trans (ProbeEq.of_eq ?_)\n";
        else start ~= "  refine step.trans (ProbeEq.of_eq ?_)\n";
        return start ~ "  simp only [traceToss, tracePoint, traceEmpty, traceComplement]\n  rfl";
    }
}

private bool number(Expression e,out Rational r) {
    if(auto l=cast(LiteralExp)e){
        if(auto n=l.asIntegerConstant()) {
            r=Rational(n.get(),BigInt(1));
            return true;
        }
        if(auto q=l.asRationalConstant()){
            auto parts=q.get();
            auto exponent=parts[3];
            if(exponent < -4096 || exponent > 4096) return false;
            auto n=parts[0], d=parts[1];
            auto factor=BigInt(parts[2])^^(exponent<0?-exponent:exponent);
            if(exponent<0) d*=factor; else n*=factor;
            r=Rational(n,d);
            return true;
        }
    }
    if(auto u=cast(UMinusExp)e) {
        if(!number(u.e,r)) return false;
        r=-r;
        return true;
    }
    if(auto b=cast(DivExp)e) {
        Rational n,d;
        if(!number(b.e1,n) || !number(b.e2,d) || d.zero) return false;
        r=n/d;
        return true;
    }
    return false;
}

private bool toss(Expression e,out Rational p) {
    auto c=cast(CallExp)e;
    auto op=isPreludeCall(c);
    return (op=="flip" || op=="bernoulli") && number(c.arg,p) && p>Rational(0) && p<Rational(1);
}

private CallExp primitive(Expression e,string name){
    auto c=cast(CallExp)e;
    auto use=c?cast(CallExp)c.e:null;
    return use && use.isSquare && isPreludeCall(use)==name ? c : null;
}

// Anchoring proves that the denominator is positive at every stage.
// In particular a diverging self-call and a failed inference are distinct.
private bool anchored(FunctionDef fd,Expression e,Row seed,out Rational probability) {
    auto read=primitive(e,"errorPr");
    auto infer=read?primitive(read.arg,"infer"):null;
    auto closure=infer?cast(LambdaExp)infer.arg:null;
    if(!closure || closure.fd.params.length || !closure.fd.body_) return false;
    // Follow the whole finite decision tree, including any rejected paths.
    // All retained coin arms have positive weight, so existence suffices.
    Run callback;
    callback.fd=fd;
    callback.inCallback=true;
    callback.seed=seed;
    auto law=callback.run(closure.fd.body_.s);
    if(callback.invalid || !callback.hasAnchor || !callback.hasCall) return false;
    probability=law.errorProbability;
    return true;
}

private bool selfCall(FunctionDef fd,Expression x){
    auto call=cast(CallExp)x;
    auto f=call?cast(Identifier)call.e:null;
    auto args=call?cast(TupleExp)call.arg:null;
    if(!f || !f.meaning || f.meaning.canonicalSource !is fd || call.isSquare || call.argumentsFirst) return false;
    if(!fd.params.length) return args && args.e.length==0;
    auto arg=cast(Identifier)call.arg;
    return fd.params.length==1 && arg && arg.meaning && arg.meaning.canonicalSource is fd.params[0].canonicalSource;
}

private alias Row=InspectionRow!Rational;

private string leanReal(Rational r) { return text("((",r,r.integral?" : ℤ":" : ℚ",") : ℝ)"); }

private struct Run {
    FunctionDef fd;
    Row seed;
    bool zeroOnly;
    struct Reading { Declaration input; Rational value; }
    bool seen,invalid;
    bool inCallback,hasAnchor,hasCall;
    string model, trace, term;
    uint budget=256;

    bool condition(Expression e,Reading[] inputs,out bool result) {
        if(auto l=cast(LiteralExp)e) {
            auto n=l.asIntegerConstant();
            if(!n || (n.get()!=0 && n.get()!=1)) return false;
            result=n.get()==1;
            return true;
        }
        if(auto u=cast(UNotExp)e) {
            if(!condition(u.e,inputs,result)) return false;
            result=!result;
            return true;
        }
        if(inCallback) return false;
        auto b=cast(ABinaryExp)e;
        if(!b) return false;
        foreach(reverse;[false,true]){
            auto lhs=reverse?b.e2:b.e1;
            auto rhs=reverse?b.e1:b.e2;
            Rational q, p;
            if(!number(rhs,q) || (zeroOnly && !q.zero)) continue;
            auto id=cast(Identifier)lhs;
            bool found;
            if(id) foreach_reverse(reading;inputs) if(id.meaning is reading.input) {
                p=reading.value;
                found=true;
                break;
            }
            if(!found) {
                if(!anchored(fd,lhs,seed,p)) return false;
                seen=true;
            }
            if(cast(EqExp)b) result=p==q;
            else if(cast(NeqExp)b) result=p!=q;
            else if(cast(GeExp)b) result=reverse ? p<=q : p>=q;
            else if(cast(GtExp)b) result=reverse ? p<q : p>q;
            else if(cast(LeExp)b) result=reverse ? p>=q : p<=q;
            else if(cast(LtExp)b) result=reverse ? p>q : p<q;
            else return false;
            return true;
        }
        return false;
    }

    Row run(Expression[] seq,Reading[] inputs=null){
        if(invalid || !budget || !seq.length) { invalid=true; return Row.init; }
        --budget;
        auto stmt=unscopedStatement(seq[0]);
        auto tail=seq[1..$];
        if(auto def=cast(DefineExp)stmt){
            auto id=cast(Identifier)def.e1;
            Rational p;
            if(!inCallback && id && id.meaning && anchored(fd,def.e2,seed,p)){
                seen=true;
                return run(tail,inputs~Reading(id.meaning,p));
            }
        } else if(auto r=cast(ReturnExp)stmt){
            Rational v;
            if(inCallback && selfCall(fd,r.e)){
                hasCall=true;
                return seed;
            }
            auto param=cast(Identifier)r.e;
            auto local=fd.params.length==1 && param && param.meaning && param.meaning.canonicalSource is fd.params[0].canonicalSource;
            if(local || (!fd.params.length && number(r.e,v))) {
                if(inCallback){
                    hasAnchor=true;
                    return Row.point(Row.Atom(v));
                }
                trace=text("(tracePoint (Distribution.Presentation.dirac ",local?"x":leanReal(v),"))");
                term=text("δ(δ(",local?"@arg@":text("(",v,":ℝ)"),"))");
                model=text("(inspectPoint (Distribution.Presentation.dirac (",v," : ℝ)))");
                return Row.point(Row.Atom(v));
            }
        } else if(auto choice=cast(IteExp)stmt){
            auto yes=choice.then?choice.then.s~tail:tail;
            auto no=choice.othw?choice.othw.s~tail:tail;
            Rational p;
            if(toss(choice.cond,p)){
                auto y=run(yes,inputs);
                auto left=model, prior=trace, fst=term;
                auto n=run(no,inputs);
                if(invalid) return Row.init;
                if(inCallback) return Row.choose(p,y,n);
                trace=text("(traceToss ",leanReal(p)," ",prior," ",trace,")");
                term=text("addD(scaleD(((1-",p,"):ℝ),",term,"),scaleD((",p,":ℝ),",fst,"))");
                model=text("(inspectToss (",p,") ",left," ",model,")");
                return Row.choose(p,y,n);
            }
            bool take;
            if(condition(choice.cond,inputs,take)) return run(take?yes:no,inputs);
        } else if(auto o=cast(ObserveExp)stmt){
            bool accept;
            if(condition(o.e,inputs,accept)){
                if(accept) return run(tail,inputs);
                model="inspectEmpty";
                trace="(traceEmpty)";
                term="zeroD(Distribution(@carrier@))";
                return Row.init;
            }
        } else if(auto check=cast(AssertExp)stmt){
            bool valid;
            if(!inCallback && condition(check.e,inputs,valid)){
                if(valid) return run(tail,inputs);
                model="(inspectPoint .zero)";
                trace="(tracePoint Distribution.Presentation.zero)";
                term="δ(zeroD(@carrier@))";
                return Row.point(Row.Atom(Rational(),true));
            }
        }
        invalid=true;
        return Row.init;
    }
}

// Restrict extensional rewriting of a helper to a sampled result
// in the outer checked program. Its continuation is otherwise opaque.
FunctionDef inspectedHelper(FunctionDef fd) {
    if(fd.params.length || !fd.body_ || !fd.body_.s.length || fd.context || fd.isSquare) return null;
    auto stmt=unscopedStatement(fd.body_.s[0]);
    Expression rhs;
    if(auto d=cast(DefineExp)stmt) rhs=d.e2;
    if(auto r=cast(ReturnExp)stmt) rhs=r.e;
    if(auto sample=primitive(rhs,"sample")) rhs=sample.arg;
    auto call=cast(CallExp)rhs;
    if(!call || call.isSquare || call.argumentsFirst) return null;
    auto id=cast(Identifier)call.e;
    auto f=id && id.meaning ? cast(FunctionDef)id.meaning.canonicalSource : null;
    if(!f || f.params.length!=1) return null;
    return f;
}

Inspection inspection(FunctionDef fd, bool helper=false){
    import astopt : noCheck;
    if(noCheck || !fd.body_ || fd.context || fd.isSquare ||
        (helper ? fd.params.length!=1 : fd.params.length || fd.ret !is ℝ())) return Inspection.init;
    // Presence tests admit a useful global classification. Keep that
    // diagnostic path separate from checking an actual chain of rows.
    auto lower=Run(fd,Row.init,true), upper=Run(fd,Row.point(Row.Atom(Rational(),true)),true);
    auto lo=lower.run(fd.body_.s);
    if(lower.invalid) return followRows(fd,helper);
    if(!lower.seen) return Inspection.init;
    auto hi=upper.run(fd.body_.s);
    if(!upper.seen || upper.invalid) return followRows(fd,helper);
    final switch(inspectRows(lo,hi)){
        case InspectionKind.impossible:
            throw new Exception("this recursive error test has no subprobability fixed point");
        case InspectionKind.incomparable:
            throw new Exception("this recursive error test has two incomparable fixed points and no least one");
        case InspectionKind.second:
            return Inspection(upper.term,null,null,null,[lower.trace,upper.trace],helper ? fd : null);
        case InspectionKind.initial:
            if(helper) return followRows(fd,helper);
            if(!lo.entries.length) return Inspection("zeroD(Distribution(ℝ))",".zero",lower.model,".zero");
            if(lo.entries.length==1){
                auto item=lo.entries[0];
                auto atom=text("δ((",item.marker.value,":ℝ))");
                auto term="δ("~atom~")";
                if(!item.weight.one) term=text("scaleD((",item.weight,":ℝ),",term,")");
                auto marker=text("(.dirac ",leanReal(item.marker.value),")");
                auto value=".dirac "~marker;
                if(!item.weight.one) value=text(".scale ",leanReal(item.weight)," (",value,")");
                return Inspection(term,value,lower.model,text("(.dirac (",item.marker.value," : ℝ))"));
            }
            break;
        case InspectionKind.unknown: break;
    }
    return followRows(fd,helper);
}

// Evaluate exact anchored readings only on reachable approximants. All
// comparisons are rational. Equality of rows suffices for prediction, but
// the certificate also checks that the last presentation repeats exactly.
private Inspection followRows(FunctionDef fd,bool helper){
    Row seed;
    string[] stages;
    foreach(i;0..16){
        auto step=Run(fd,seed);
        auto next=step.run(fd.body_.s);
        if(step.invalid || !step.seen) return Inspection.init;
        final switch(rowStep(seed,next)){
            case RowStep.decrease: return Inspection.init;
            case RowStep.grow:
                stages~=step.trace;
                seed=next;
                break;
            case RowStep.equal:
                if(!stages.length || stages[$-1]!=step.trace) stages~=step.trace;
                return Inspection(step.term,null,null,null,stages,helper ? fd : null);
        }
    }
    // The search budget bounds compilation, never the inferred law.
    return Inspection.init;
}
