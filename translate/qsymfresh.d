// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymfresh;

import ast.expression, ast.type;
import ast.semantic_ : isPreludeCall;
import qsym.number : Rational, BigInt;

// Exact, effect-free constants. A denominator is never assumed nonzero.
bool number(Expression e,out Rational r) {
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

// Only a fresh sample can be reduced here. Replacing reads of a stored
// sample independently would lose their correlation. Keep the original
// operands so the source interpretation does not consume the computed mass.
struct UniformComparison {
    string op;
    bool reversed;
    Expression lo, hi, cut, condition, yes, no;
    Rational a, b, yesCut, noCut;

    Rational probability(Rational c) {
        auto t = c < a ? a : c > b ? b : c;
        auto p = (t-a)/(b-a);
        switch (op) {
            case "lt": case "le": return reversed ? Rational(1)-p : p;
            case "gt": case "ge": return reversed ? p : Rational(1)-p;
            case "eq": return Rational(0);
            case "ne": return Rational(1);
            default: assert(false);
        }
    }
}

UniformComparison uniformComparison(ABinaryExp e) {
    UniformComparison g;
    g.reversed = cast(CallExp)e.e2 !is null;
    auto draw = g.reversed ? cast(CallExp)e.e2 : cast(CallExp)e.e1;
    if (!draw || isPreludeCall(draw) != "uniform") return UniformComparison.init;
    auto args = cast(TupleExp)draw.arg;
    if (!args || args.e.length != 2) return UniformComparison.init;
    if (cast(LtExp)e) g.op = "lt";
    else if (cast(LeExp)e) g.op = "le";
    else if (cast(GtExp)e) g.op = "gt";
    else if (cast(GeExp)e) g.op = "ge";
    else if (cast(EqExp)e) g.op = "eq";
    else if (cast(NeqExp)e) g.op = "ne";
    else return UniformComparison.init;
    g.lo = args.e[0];
    g.hi = args.e[1];
    g.cut = g.reversed ? e.e1 : e.e2;
    if (!number(g.lo,g.a) || !number(g.hi,g.b) || g.a >= g.b)
        return UniformComparison.init;
    if (number(g.cut,g.yesCut)) return g;
    // Enumerate a finite cut without sampling the condition again. Only a
    // previously bound Boolean is read, so moving that read is effect-free.
    auto choice = cast(IteExp)g.cut;
    if (choice && choice.then && choice.othw && choice.then.s.length==1 && choice.othw.s.length==1) {
        g.condition = choice.cond;
        g.yes = choice.then.s[0];
        g.no = choice.othw.s[0];
        if (!number(g.yes,g.yesCut) || !number(g.no,g.noCut)) return UniformComparison.init;
    } else if (g.cut.type is Bool()) {
        g.condition = g.cut;
        g.yesCut = Rational(1);
        g.noCut = Rational(0);
    }
    if (!cast(Identifier)g.condition || g.condition.type !is Bool()) return UniformComparison.init;
    return g;
}
