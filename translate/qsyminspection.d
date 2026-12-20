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

    string proof(){
        return "by\n" ~
            "  have law : source.run = some (" ~ value ~ ") := by\n" ~
            "    unfold source\n" ~
            "    refine (firstInspection _ (" ~ marker ~ " : Distribution.D ℝ) " ~ model ~ " ?_ ?_ ?_).trans ?_\n" ~
            "    · psi_inspection_step\n    · psi_inspection_step\n    · psi_inspection_step\n" ~
            "    · norm_num\n" ~
            "  try unfold successesReal\n  rw [law]\n  rfl";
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
    return f && f.meaning && f.meaning.canonicalSource is fd && !call.isSquare &&
        !call.argumentsFirst && args && args.e.length==0;
}

private alias Row=InspectionRow!Rational;

private struct Run {
    FunctionDef fd;
    bool positive;
    bool seen,invalid;
    bool inCallback,hasAnchor,hasCall;
    string model;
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
            if(number(r.e,v)) {
                if(inCallback){
                    hasAnchor=true;
                    return Row.init;
                }
                model=text("(inspectPoint (Distribution.Presentation.dirac (",v," : ℝ)))");
                return Row.point(Row.Atom(v));
            }
        } else if(auto choice=cast(IteExp)stmt){
            auto yes=choice.then?choice.then.s~tail:tail;
            auto no=choice.othw?choice.othw.s~tail:tail;
            Rational p;
            if(toss(choice.cond,p)){
                auto y=run(yes,input);
                auto left=model;
                auto n=run(no,input);
                if(invalid || inCallback) return Row.init;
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
                return Row.init;
            }
        } else if(auto check=cast(AssertExp)stmt){
            bool valid;
            if(!inCallback && condition(check.e,input,valid)){
                if(valid) return run(tail,input);
                model="(inspectPoint .zero)";
                return Row.point(Row.Atom(Rational(),true));
            }
        }
        invalid=true;
        return Row.init;
    }
}

Inspection inspection(FunctionDef fd){
    import astopt : noCheck;
    if(noCheck || !fd.body_ || fd.context || fd.params.length || fd.isSquare || fd.ret !is ℝ()) return Inspection.init;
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
        case InspectionKind.initial:
            if(!lo.entries.length) return Inspection("zeroD(Distribution(ℝ))",".zero",lower.model,".zero");
            if(lo.entries.length==1){
                auto item=lo.entries[0];
                auto atom=text("δ((",item.marker.value,":ℝ))");
                auto term="δ("~atom~")";
                if(!item.weight.one) term=text("scaleD((",item.weight,":ℝ),",term,")");
                string leanReal(Rational r) { return text("((",r,r.integral?" : ℤ":" : ℚ",") : ℝ)"); }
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
