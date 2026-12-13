// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymcrossing;

import qsym.number : Rational;
import std.conv : to;

// For N draws until crossing a gap of t uniform widths, Pr(N>n)
// is the volume of the simplex of side t inside the unit n-cube.
// Inclusion-exclusion over coordinates exceeding one gives
//   Pr(N>n) = Σ_{0≤k<t} (-1)^k binom(n,k)(t-k)^n/n!.
// Subtracting two consecutive tails changes the exponent to n-1
// and introduces the common factor n-t. Summing the tails instead
// gives Σ_{0≤k<t} (-1)^k (t-k)^k exp(t-k)/k! for the mean.
// Observe the counter only at the terminal query. Intermediate stages
// and calls from other PSI functions retain their original kernels.
struct UniformCrossing {
    Rational gap, start, stride;
    uint terms; // ceil(gap)

    private string count(string axis) const {
        auto n = start.zero ? axis : axis ~ "-" ~ start.toString;
        return stride.one ? n : (start.zero ? n : "(" ~ n ~ ")") ~ "/" ~ stride.toString;
    }

    private string origin() const {
        return (start+stride*Rational(terms)).toString;
    }

    private string powers(string n, string exponent) const {
        string sum;
        foreach (k; 0..terms) {
            auto width = gap-Rational(k);
            auto base = width.integral ? width.toString : "(" ~ width.toString ~ ")";
            auto weight = k == 0 ? "" : k == 1 ? n : "binom(" ~ n ~ "," ~ to!string(k) ~ ")";
            if (!width.one) weight ~= (weight.length ? "·" : "") ~ base ~ "^" ~ exponent;
            sum ~= (k == 0 ? "" : k%2 ? "-" : "+") ~ (weight.length ? weight : "1");
        }
        return terms == 1 ? sum : "(" ~ sum ~ ")";
    }

    string measure(string axis) const {
        auto i = axis == "i" ? "i'" : "i";
        auto n = "(" ~ i ~ "+" ~ to!string(terms) ~ ")";
        auto exponent = terms == 1 ? i : "(" ~ i ~ "+" ~ to!string(terms-1) ~ ")";
        auto value = origin ~ "+" ~ (stride.one ? "" : stride.toString ~ "·") ~ i;
        auto offset = Rational(terms)-gap;
        auto factor = offset.zero ? i : "(" ~ i ~ "+" ~ offset.toString ~ ")";
        auto sum = powers(n,exponent);
        auto weight = gap.one ? factor : terms == 1 ? sum ~ "·" ~ factor : factor ~ "·" ~ sum;
        return "∑(" ~ i ~ ":ℕ). " ~ weight ~ "/" ~ n ~ "!·δ(" ~ value ~ ")[" ~ axis ~ "]";
    }

    string pmf(string axis) const {
        auto n = count(axis);
        auto arg = n == axis ? axis : "(" ~ n ~ ")";
        auto sum = gap.one ? "" : powers(arg,"(" ~ n ~ "-1)") ~ "·";
        return "if " ~ n ~ "∈ℕ∧" ~ to!string(terms) ~ "≤" ~ n ~ " then " ~ sum ~
            "(" ~ n ~ "-" ~ gap.toString ~ ")/" ~ arg ~ "! else 0";
    }

    string cdf(string axis) const {
        auto n = "⌊" ~ count(axis) ~ "⌋";
        return "if " ~ axis ~ "<" ~ origin ~ " then 0 else 1-" ~ powers(n,n) ~ "/" ~ n ~ "!";
    }

    string expectation() const {
        auto mean = start.zero ? "" : start.toString ~ "+";
        foreach (k; 0..terms) {
            auto width = gap-Rational(k);
            auto coefficient = Rational(1);
            foreach (j; 1..k+1) coefficient = coefficient*width/Rational(j);
            coefficient = coefficient*stride;
            mean ~= (k == 0 ? "" : k%2 ? "-" : "+") ~ (coefficient.one ? "" : coefficient.toString ~ "·") ~
                "exp(" ~ width.toString ~ ")";
        }
        return mean;
    }
}

mixin template QCrossing() {
    import qsymcrossing : UniformCrossing;
    import qsym.number : Rational;
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : isPreludeCall;
    import astopt : trace, deferIntegration;

    bool uniformCrossing(FunctionDef entry, out UniformCrossing law) {
        if (trace || deferIntegration || entry.params.length || entry.context || !entry.body_ ||
            entry.body_.s.length != 4 || entry.capturedDecls.length) return false;
        auto body = entry.body_.s;
        auto loop = cast(WhileExp)unscopedStatement(body[2]);
        auto ret = cast(ReturnExp)unscopedStatement(body[3]);
        if (!loop || loop.bdy.s.length != 2 || !ret || !ret.e) return false;
        auto counter = cast(Identifier)observationOperand(ret.e);
        auto guard = cast(ABinaryExp)observationOperand(loop.cond);
        if (!counter || !guard || (counter.type !is ℕt() && counter.type !is ℤt())) return false;
        bool up = !!cast(LtExp)guard || !!cast(LeExp)guard;
        if (!up && !cast(GtExp)guard && !cast(GeExp)guard) return false;
        auto total = cast(Identifier)observationOperand(guard.e1);
        auto bound = guard.e2;
        if (!total) {
            total = cast(Identifier)observationOperand(guard.e2);
            bound = guard.e1;
            up = !up;
        }
        Rational limit, initial, width;
        if (!total || total.type !is ℝ() || total.name == counter.name || !thresholdConstant(bound,limit))
            return false;

        // The two distinct local declarations and two direct updates
        // exclude aliases, return paths, extra draws and other effects.
        bool haveCounter, haveTotal;
        foreach (s; body[0..2]) {
            auto def = cast(DefineExp)unscopedStatement(s);
            if (!def) return false;
            auto id = cast(Identifier)def.e1;
            if (!id) return false;
            if (id.name == counter.name) {
                if (!thresholdConstant(def.e2,law.start) || !law.start.integral || law.start < Rational(0)) return false;
                haveCounter = true;
            } else if (id.name == total.name) {
                if (!thresholdConstant(def.e2,initial)) return false;
                haveTotal = true;
            }
        }
        if (!haveCounter || !haveTotal) return false;

        foreach (s; loop.bdy.s) {
            auto update = cast(ABinaryExp)unscopedStatement(s);
            if (!update) return false;
            auto id = cast(Identifier)update.e1;
            if (!id) return false;
            auto amount = observationOperand(update.e2);
            bool subtract = !!cast(SubAssignExp)update;
            if (cast(AssignExp)update) {
                auto op = cast(ABinaryExp)amount;
                if (!op || (!cast(AddExp)op && !cast(SubExp)op)) return false;
                auto old = cast(Identifier)observationOperand(op.e1);
                if (!old || old.name != id.name) return false;
                amount = observationOperand(op.e2);
                subtract = !!cast(SubExp)op;
            } else if (!subtract && !cast(AddAssignExp)update) return false;
            if (id.name == counter.name) {
                if (subtract || !thresholdConstant(amount,law.stride) ||
                    !law.stride.integral || law.stride <= Rational(0)) return false;
            } else if (id.name == total.name) {
                auto draw = cast(CallExp)amount;
                if (!draw || isPreludeCall(draw) != "uniform") return false;
                auto args = cast(TupleExp)observationOperand(draw.arg);
                Rational lo, hi;
                if (!args || args.e.length != 2 || !thresholdConstant(args.e[0],lo) ||
                    !thresholdConstant(args.e[1],hi) || lo >= hi) return false;
                if (up == subtract ? !hi.zero : !lo.zero) return false;
                width = hi-lo;
            }
        }
        if (law.stride.zero || width.zero) return false;
        law.gap = (up ? limit-initial : initial-limit)/width;
        // Each unit interval adds a term to every printed expression.
        // Keep a larger program residual instead of truncating this sum.
        if (law.gap <= Rational(0) || law.gap > Rational(8)) return false;
        while (Rational(law.terms) < law.gap) ++law.terms;
        return true;
    }
}
