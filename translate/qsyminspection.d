module qsyminspection;

import ast.declaration, ast.expression, ast.type;
import ast.semantic_ : isPreludeCall;
import qsymobserve : unscopedStatement;
import qsym.inspection : InspectionRow, InspectionKind, inspectRows;
import qsym.number : Rational, BigInt;
import std.conv : text;

// A finite inspection may distinguish the presence of errors even inside a
// normalized callback. Preserve the two rows separately. The zero stage has
// no errors and every strictly positive error has the same control flow.
struct Inspection {
    string term;
    string value, model;
    string marker;
    string previous, current;
    FunctionDef helper;
    bool extended() const { return previous.length != 0; }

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
        string start="by\n";
        if(helper) {
            auto name=text("«call_",helper.getName,"»");
            start ~= "  have step : ∀ x, ProbeEq (" ~ name ~ " x).run (some " ~ current ~ ".law) := by\n"
                  ~ "    intro x\n    unfold " ~ name ~ "\n";
        } else start ~= "  have step : ProbeEq source.run (some " ~ current ~ ".law) := by\n    unfold source recursive\n";
        start ~= "    refine traceTwo _ _ " ~ previous ~ " _ ?_ ?_ ?_ ?_ ?_\n" ~
                 "    psi_trace_steps\n";
        if(helper) start ~=
                 "  simp only [source, PSI.closure, assign, Option.some_bind, sampleChecked, sample]\n" ~
                 "  first\n  | refine ((step _).sample _).trans (ProbeEq.of_eq ?_)\n" ~
                 "  | refine ((ProbeEq.underChecked step _).sample _).trans (ProbeEq.of_eq ?_)\n";
        else start ~= "  refine step.trans (ProbeEq.of_eq ?_)\n";
        return start ~ "  simp only [traceToss, tracePoint, traceEmpty]\n" ~
            "  rw [sub_eq_add_neg, ← neg_one_mul, ← Int.cast_one, ← Int.cast_neg]\n  rfl";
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
private bool anchored(FunctionDef fd,Expression e) {
    auto read=primitive(e,"errorPr");
    auto infer=read?primitive(read.arg,"infer"):null;
    auto closure=infer?cast(LambdaExp)infer.arg:null;
    if(!closure || closure.fd.params.length || !closure.fd.body_) return false;
    // Follow the whole finite decision tree, including any rejected paths.
    // All retained coin arms have positive weight, so existence suffices.
    Run callback;
    callback.fd=fd;
    callback.inCallback=true;
    callback.run(closure.fd.body_.s);
    return !callback.invalid && callback.hasAnchor && callback.hasCall;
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
    bool positive;
    bool seen,invalid;
    bool inCallback,hasAnchor,hasCall;
    string model, trace, term;
    uint budget=256;

    bool condition(Expression e,Declaration input,out bool result) {
        if(auto l=cast(LiteralExp)e) {
            auto n=l.asIntegerConstant();
            if(!n || (n.get()!=0 && n.get()!=1)) return false;
            result=n.get()==1;
            return true;
        }
        if(auto u=cast(UNotExp)e) {
            if(!condition(u.e,input,result)) return false;
            result=!result;
            return true;
        }
        if(inCallback) return false;
        auto b=cast(ABinaryExp)e;
        if(!b) return false;
        foreach(reverse;[false,true]){
            auto lhs=reverse?b.e2:b.e1;
            auto rhs=reverse?b.e1:b.e2;
            Rational q;
            if(!number(rhs,q) || !q.zero) continue;
            auto id=cast(Identifier)lhs;
            if(!input || !id || id.meaning !is input) {
                if(!anchored(fd,lhs)) return false;
                seen=true;
            }
            if(cast(EqExp)b || (reverse?!!cast(GeExp)b:!!cast(LeExp)b)) result=!positive;
            else if(cast(NeqExp)b || (reverse?!!cast(LtExp)b:!!cast(GtExp)b)) result=positive;
            else return false;
            return true;
        }
        return false;
    }

    Row run(Expression[] seq,Declaration input=null){
        if(invalid || !budget || !seq.length) { invalid=true; return Row.init; }
        --budget;
        auto stmt=unscopedStatement(seq[0]);
        auto tail=seq[1..$];
        if(auto def=cast(DefineExp)stmt){
            auto id=cast(Identifier)def.e1;
            if(!inCallback && id && id.meaning && anchored(fd,def.e2)){
                seen=true;
                return run(tail,id.meaning);
            }
        } else if(auto r=cast(ReturnExp)stmt){
            Rational v;
            if(inCallback && selfCall(fd,r.e)){
                hasCall=true;
                return Row.init;
            }
            auto param=cast(Identifier)r.e;
            auto local=fd.params.length==1 && param && param.meaning && param.meaning.canonicalSource is fd.params[0].canonicalSource;
            if(local || (!fd.params.length && number(r.e,v))) {
                if(inCallback){
                    hasAnchor=true;
                    return Row.init;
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
                auto y=run(yes,input);
                auto left=model, prior=trace, fst=term;
                auto n=run(no,input);
                if(invalid || inCallback) return Row.init;
                trace=text("(traceToss ",leanReal(p)," ",prior," ",trace,")");
                term=text("addD(scaleD(((1-",p,"):ℝ),",term,"),scaleD((",p,":ℝ),",fst,"))");
                model=text("(inspectToss (",p,") ",left," ",model,")");
                return Row.choose(p,y,n);
            }
            bool take;
            if(condition(choice.cond,input,take)) return run(take?yes:no,input);
        } else if(auto o=cast(ObserveExp)stmt){
            bool accept;
            if(condition(o.e,input,accept)){
                if(accept) return run(tail,input);
                model="inspectEmpty";
                trace="(traceEmpty)";
                term="zeroD(Distribution(@carrier@))";
                return Row.init;
            }
        } else if(auto check=cast(AssertExp)stmt){
            bool valid;
            if(!inCallback && condition(check.e,input,valid)){
                if(valid) return run(tail,input);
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
    auto lower=Run(fd,false), upper=Run(fd,true);
    auto lo=lower.run(fd.body_.s);
    if(!lower.seen || lower.invalid) return Inspection.init;
    auto hi=upper.run(fd.body_.s);
    if(!upper.seen || upper.invalid) return Inspection.init;
    final switch(inspectRows(lo,hi)){
        case InspectionKind.impossible:
            throw new Exception("this recursive error test has no subprobability fixed point");
        case InspectionKind.incomparable:
            throw new Exception("this recursive error test has two incomparable fixed points and no least one");
        case InspectionKind.second:
            return Inspection(upper.term,null,null,null,lower.trace,upper.trace,helper ? fd : null);
        case InspectionKind.initial:
            if(helper) return Inspection.init;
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
    return Inspection.init;
}
