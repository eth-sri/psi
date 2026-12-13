// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsympiecewise;

import qsym.number : Rational;
import qsymcontinuous : ContinuousLaw;
import samplefrom : Token;
import std.conv : text;

// Coordinates are expressed in the original sample x, so assignments and
// aliases cannot introduce independence. Only rational quadratics are needed.
struct QuadraticMap {
    Rational offset, slope, quadratic;
    bool reciprocal;
    bool constant() const { return slope.zero && quadratic.zero; }
    Rational at(Rational x) { return offset + x*(slope + quadratic*x); }
    Rational derivative(Rational x) { return slope + Rational(2)*quadratic*x; }
    QuadraticMap times(Rational q) { return QuadraticMap(offset*q,slope*q,quadratic*q); }
    QuadraticMap plus(QuadraticMap b) {
        return QuadraticMap(offset+b.offset,slope+b.slope,quadratic+b.quadratic);
    }
}

// Each branch covers one part of the source measure. Push each part
// forward separately, summing contributions where the images overlap.
struct MapBranch {
    Token source;
    Rational a, b;
    QuadraticMap test; // test(x) < 0, or ≤ 0
    bool closed, split;

    string push(QuadraticMap f) {
        auto law = ContinuousLaw(source,text("(",a,")"),text("(",b,")"));
        string factor, extra;
        if (f.constant) {
            if (!split || !test.quadratic.zero || test.slope.zero) return null;
            // Clipping a whole interval to a constant creates an atom.
            auto cut = -test.offset / test.slope;
            string cdf;
            if (source == Token.gauss) {
                cdf = text("((1+erf((",cut-a,")/sqrt((",Rational(2)*b,"))))/2)");
            } else {
                auto p = cut <= a ? Rational(0) : cut >= b ? Rational(1) : (cut-a)/(b-a);
                cdf = text("(",p,":ℝ)");
            }
            if (test.slope < Rational(0)) cdf = "(1-" ~ cdf ~ ")";
            return text("scaleD(",cdf,",δ((",f.offset,":ℝ)))");
        }
        if (f.quadratic.zero) {
            auto x = text("((t-(",f.offset,"))/(",f.slope,"))");
            factor = text("(",f.slope < Rational(0) ? -f.slope : f.slope,")");
            if (split) {
                auto op = closed ? "≤" : "<";
                auto testAt = text("(",test.offset,")+(",test.slope,")*",x,"+(",test.quadratic,")*",x,"^2");
                extra = text("[",testAt,op,"0]*");
            }
            if (source == Token.uniform) extra ~= "[" ~ law.support(x) ~ "]*";
            factor = law.weight(x) ~ "/" ~ factor;
        } else {
            // On a monotone uniform interval, |f'(x)|² = b²+4a(t-c).
            // Exclude a critical endpoint before taking the reciprocal.
            if (source != Token.uniform) return null;
            auto lo = a, hi = b;
            string leftOp = "≤", rightOp = "≤";
            if (split) {
                if (!test.quadratic.zero || test.slope.zero) return null;
                auto cut = -test.offset/test.slope;
                if (test.slope > Rational(0) && cut <= hi) {
                    hi = cut;
                    if (!closed) rightOp = "<";
                }
                if (test.slope < Rational(0) && cut >= lo) {
                    lo = cut;
                    if (!closed) leftOp = "<";
                }
                if (lo >= hi) return "zeroD(ℝ)";
            }
            if (f.derivative(lo)*f.derivative(hi) < Rational(0)) return null;
            auto left = f.at(lo), right = f.at(hi);
            if (right < left) {
                import std.algorithm : swap;
                swap(left,right);
                swap(leftOp,rightOp);
            }
            auto y = f.reciprocal ? "(1/t)" : "t";
            auto disc = text("((",f.slope*f.slope,")+(",Rational(4)*f.quadratic,")*(",y,"-(",f.offset,")))");
            factor = text("1/((",b-a,")*sqrt(",disc,"))");
            if (f.reciprocal) factor ~= "/t^2";
            factor = text("(if (",left,")",leftOp,y,"∧",y,rightOp,"(",right,")∧0<",disc," then ",factor," else 0)");
            if (f.reciprocal) factor = "(if 0<t then " ~ factor ~ " else 0)";
        }
        return "weightD(λ(t:ℝ)." ~ extra ~ factor ~ ",lebesgueD())";
    }
}

mixin template QPiecewise() {
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : isPreludeCall;
    import qsympiecewise : QuadraticMap, MapBranch;
    import qsym.number : Rational;
    import samplefrom : Token;

    private string piecewiseReturn(FunctionDef entry) {
        alias Values = QuadraticMap[Declaration];
        auto body = entry.body_.s;
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        if (!ret || !ret.e) return null;
        MapBranch branch;
        Values values;
        bool lookup(Declaration d, out QuadraticMap v) {
            for (; d; d = d.splitFrom)
                if (auto item = d in values) { v = *item; return true; }
            return false;
        }

        bool read(Expression expr, out QuadraticMap result) {
            auto e = observationOperand(expr);
            auto ty = isNumericTy(e.type);
            if (!ty || ty > NumericType.ℝ) return false;
            if (auto ann = cast(TypeAnnotationExp)e)
                return isNumericTy(ann.e.type) <= ty && read(ann.e,result);
            if (auto id = cast(Identifier)e) return lookup(id.meaning,result);
            if (auto literal = cast(LiteralExp)e) {
                auto n = observedScalar(literal,null);
                if (!n.constant || n.value.words > 32) return false;
                result.offset = n.value;
                return true;
            }
            if (ty == NumericType.Bool) return false;
            QuadraticMap l, r;
            if (auto call = cast(CallExp)e) {
                auto kind = continuousKind(call);
                if (kind != Token.gauss && kind != Token.uniform) return false;
                auto args = cast(TupleExp)call.arg;
                if (!args || args.e.length != 2 || !read(args.e[0],l) || !read(args.e[1],r) ||
                    branch.source != Token.none || !l.constant || !r.constant ||
                    (kind == Token.gauss ? Rational(0) : l.offset) >= r.offset) return false;
                branch = MapBranch(kind,l.offset,r.offset);
                result.slope = Rational(1);
                return true;
            }
            if (auto neg = cast(UMinusExp)e) {
                if (!read(neg.e,l) || l.reciprocal) return false;
                result = l.times(Rational(-1));
                return true;
            }
            auto op = cast(ABinaryExp)e;
            if (!op || !read(op.e1,l) || !read(op.e2,r) || l.reciprocal || r.reciprocal) return false;
            if (cast(AddExp)e) result = l.plus(r);
            else if (cast(SubExp)e) result = l.plus(r.times(Rational(-1)));
            else if (cast(MulExp)e && l.constant) result = r.times(l.offset);
            else if (cast(MulExp)e && r.constant) result = l.times(r.offset);
            else if (cast(DivExp)e && r.constant && !r.offset.zero) result = l.times(r.offset.inverse);
            else if (cast(MulExp)e || (cast(PowExp)e && r.constant && r.offset == Rational(2))) {
                if (cast(PowExp)e) r = l;
                if (!l.quadratic.zero || !r.quadratic.zero) return false;
                result = QuadraticMap(l.offset*r.offset,l.offset*r.slope+l.slope*r.offset,l.slope*r.slope);
            } else if (cast(DivExp)e && l.constant && l.offset.one && !r.quadratic.zero &&
                       branch.source == Token.uniform && r.derivative(branch.a)*r.derivative(branch.b) >= Rational(0) &&
                       r.at(branch.a) >= Rational(0) && r.at(branch.b) >= Rational(0)) {
                // A monotone nonconstant polynomial can vanish only at a
                // null endpoint here, even if this definition is unused.
                result = r;
                result.reciprocal = true;
            } else return false;
            return result.offset.words <= 32 && result.slope.words <= 32 && result.quadratic.words <= 32;
        }

        string path(bool yes) {
            values = null;
            branch = MapBranch.init;
            foreach (s; body[0..$-1]) {
                auto e = unscopedStatement(s);
                auto decision = cast(IteExp)e;
                if (!decision) {
                    if (!updateCoordinate(e,values,&read)) return null;
                    continue;
                }
                if (branch.split || branch.source == Token.none) return null;
                auto cmp = cast(ABinaryExp)observationOperand(decision.cond);
                QuadraticMap l, r;
                if (!cmp || !read(cmp.e1,l) || !read(cmp.e2,r) || l.reciprocal || r.reciprocal) return null;
                bool lt = !!cast(LtExp)cmp || !!cast(LeExp)cmp;
                if (!lt && !cast(GtExp)cmp && !cast(GeExp)cmp) return null;
                branch.split = true;
                branch.closed = (!!cast(LeExp)cmp || !!cast(GeExp)cmp) == yes;
                branch.test = l.plus(r.times(Rational(-1))).times(Rational(lt == yes ? 1 : -1));
                auto block = yes ? decision.then : decision.othw;
                if (!block) continue;
                foreach (stmt; block.s) if (!updateCoordinate(unscopedStatement(stmt),values,&read)) return null;
                if (block.blscope_) foreach (d; block.blscope_.mergedVars) {
                    QuadraticMap v;
                    if (!lookup(d,v)) return null;
                    values[d.mergedInto] = v;
                }
            }
            auto expr = observationOperand(ret.e);
            QuadraticMap result;
            auto call = cast(CallExp)expr;
            auto name = call && !branch.split ? isPreludeCall(call) : "";
            if (name == "abs") {
                if (!read(call.arg,result) || result.reciprocal) return null;
                branch.split = true;
                branch.closed = !yes;
                branch.test = result.times(Rational(yes ? 1 : -1));
                if (yes) result = result.times(Rational(-1));
            } else if (name == "min" || name == "max") {
                auto args = cast(TupleExp)call.arg;
                QuadraticMap l, r;
                if (!args || args.e.length != 2 || !read(args.e[0],l) || !read(args.e[1],r) ||
                    l.reciprocal || r.reciprocal) return null;
                branch.split = true;
                branch.closed = !yes;
                auto sign = (name == "max") == yes ? 1 : -1;
                branch.test = l.plus(r.times(Rational(-1))).times(Rational(sign));
                result = yes ? r : l;
            } else if (!read(expr,result)) return null;
            if (branch.source == Token.none || (!branch.split && result.quadratic.zero)) return null;
            return branch.push(result);
        }
        auto first = path(true);
        if (!first || !branch.split) return first;
        auto second = path(false);
        return second ? "addD(" ~ first ~ "," ~ second ~ ")" : null;
    }
}
