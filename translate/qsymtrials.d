// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymtrials;

import qsym.number : Rational;

Rational inverseBeta(long a, long b) {
    auto c = Rational(b);
    foreach (i; 1L .. a) c = c * Rational(b+i) / Rational(i);
    return c;
}

mixin template QTrials() {
    import qsymtrials : inverseBeta;
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : isPreludeCall;
    import astopt : trace, deferIntegration;
    import std.conv : text;

    // An integer beta prior and any collection of conditional Bernoulli
    // draws have joint weight p^(a-1+s) (1-p)^(b-1+f) / B(a,b).
    // Give every draw its own identity. Observing the same draw twice
    // only restricts it once. Unobserved draws that are not returned
    // integrate to one. Do not divide out the evidence at translation.
    private string trialLaw(FunctionDef fd) {
        auto body = fd.body_.s;
        if (trace || deferIntegration || body.length < 3) return null;
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        if (!ret || !ret.e) return null;
        Rational[Declaration] captures, powers;
        bool constant(Expression e, out Rational q) {
            return thresholdConstant(e,q,captures);
        }
        Declaration variable(Expression e) {
            auto id = cast(Identifier)observationOperand(e);
            return id ? id.meaning : null;
        }
        bool same(Declaration d, Declaration key) {
            return d && key && (d is key || d.isSplitFrom(key));
        }
        // Track powers of one sampled coordinate by declaration. A second
        // sampler, even with identical parameters, is an independent draw.
        Rational a,b;
        bool coordinate(Expression e, out Rational power, bool allowPrior = false) {
            e = observationOperand(e);
            for (auto d = variable(e); d; d = d.splitFrom)
                if (auto exponent = d in powers) {
                    power = *exponent;
                    return true;
                }
            if (auto op = cast(PowExp)e) {
                Rational exponent;
                if (isNumericTy(op.type) != NumericType.ℝ || !constant(op.e2,exponent) ||
                    exponent <= Rational(0) || !coordinate(op.e1,power,allowPrior)) return false;
                power = power * exponent;
                return power.words <= 8;
            }
            auto prior = cast(CallExp)e;
            if (!allowPrior || !a.zero || !prior) return false;
            auto name = isPreludeCall(prior);
            if (name != "uniform" && name != "beta") return false;
            auto args = cast(TupleExp)observationOperand(prior.arg);
            Rational left,right;
            if (!args || args.e.length != 2 || !constant(args.e[0],left) ||
                !constant(args.e[1],right) || !left.small || !right.small) return false;
            if (name == "uniform") {
                if (!left.zero || !right.one) return false;
                left = Rational(1);
            }
            if (left.integer < 1 || right.integer < 1 ||
                left.integer > 64 || right.integer > 64) return false;
            a = left;
            b = right;
            power = Rational(1);
            return true;
        }

        // For X ~ Beta(a,1), Pr[X^r ≤ t] = t^(a/r) on the unit
        // interval. Use the transformed normalization constant exactly
        // once. Mixing trials of X and X^r needs a different likelihood.
        long alpha,beta;
        Rational chosen,initial;
        bool parameter(Expression e) {
            Rational power;
            if (!coordinate(e,power)) return false;
            if (!chosen.zero) return chosen == power;
            if (!power.one && !b.one) return false;
            auto shape = a / power;
            if (!shape.small || shape.integer < 1 || shape.integer > 64) return false;
            chosen = power;
            alpha = shape.integer;
            beta = b.integer;
            initial = inverseBeta(alpha,beta);
            return true;
        }
        int[Declaration] draws;
        int[] fixed; // -1 for a free draw
        int trial(Expression e) {
            if (auto id = variable(e)) {
                foreach (key,i; draws) if (same(id,key)) return i;
                return -1;
            }
            auto sample = cast(CallExp)observationOperand(e);
            if (!sample || fixed.length >= 64) return -1;
            auto kind = isPreludeCall(sample);
            if ((kind != "flip" && kind != "bernoulli") || !parameter(sample.arg)) return -1;
            fixed ~= -1;
            return cast(int)fixed.length-1;
        }
        int[][Declaration] data;
        Declaration index;
        long position;
        bool bit(Expression e, out int value) {
            auto lookup = cast(IndexExp)observationOperand(e);
            if (lookup) {
                auto id = variable(lookup.e);
                if (!index || !same(variable(lookup.a),index) || position < 0) return false;
                foreach (key,values; data) if (same(id,key) && position < values.length) {
                    value = values[position];
                    return true;
                }
                return false;
            }
            Rational n;
            if (!constant(e,n) || !n.zero && !n.one) return false;
            value = n.one;
            return true;
        }
        bool impossible;
        bool observe(Expression stmt) {
            auto o = cast(ObserveExp)unscopedStatement(stmt);
            if (!o) return false;
            auto test = observationOperand(o.e);
            int value = 1;
            if (auto negate = cast(UNotExp)test) {
                test = negate.e;
                value = 0;
            } else if (cast(EqExp)test || cast(NeqExp)test) {
                auto cmp = cast(ABinaryExp)test;
                if (bit(cmp.e2,value)) test = cmp.e1;
                else if (bit(cmp.e1,value)) test = cmp.e2;
                else return false;
                if (cast(NeqExp)cmp) value = 1-value;
            }
            auto i = trial(test);
            if (i < 0) return false;
            if (fixed[i] >= 0) impossible |= fixed[i] != value;
            else {
                fixed[i] = value;
                if (value) ++alpha; else ++beta;
            }
            return true;
        }
        bool bound(Expression e, out long n) {
            auto field = cast(FieldExp)observationOperand(e);
            if (field && field.f.name == "length" && !field.f.meaning) {
                auto d = variable(field.e);
                foreach (key,xs; data) if (same(d,key)) {
                    n = xs.length;
                    return true;
                }
            }
            Rational q;
            if (!constant(e,q) || !q.small || q.integer < 0 || q.integer > 64) return false;
            n = q.integer;
            return true;
        }
        foreach (raw; body[0..$-1]) {
            auto stmt = unscopedStatement(raw);
            if (auto discard = cast(ForgetExp)stmt) {
                if (discard.val) return null;
            } else if (auto d = cast(DefineExp)stmt) {
                auto id = cast(Identifier)d.e1;
                if (!id) return null;
                auto target = destination(id,d.replacements);
                auto rhs = observationOperand(d.e2);
                auto v = cast(VectorExp)rhs; auto t = cast(TupleExp)rhs;
                Rational q;
                if (constant(rhs,q)) captures[target] = q;
                else if (coordinate(rhs,q,true)) powers[target] = q;
                else if (v || t) {
                    auto fields = v ? v.e : t.e;
                    if (fields.length > 64) return null;
                    foreach (field; fields) {
                        int n;
                        if (!bit(field,n)) return null;
                        data[target] ~= n;
                    }
                } else {
                    auto i = trial(rhs);
                    if (i < 0) return null;
                    draws[target] = i;
                }
            } else if (auto loop = cast(ForExp)stmt) {
                auto range = loop.aggr.isRange;
                long low,high;
                if (!range || range.leftExclusive || !range.rightExclusive || range.step ||
                    !bound(range.left,low) || !bound(range.right,high) || low >= high) return null;
                index = loop.loopVar;
                foreach (j; low..high) {
                    position = j;
                    foreach (s; loop.bdy.s) if (!observe(s)) return null;
                }
                index = null;
            } else if (!observe(stmt)) return null;
        }
        auto result = observationOperand(ret.e);
        if (parameter(result)) {
            if (isNumericTy(fd.ret) != NumericType.ℝ) return null;
            if ((chosen.one && alpha+beta == a.integer+b.integer) || alpha+beta > 32) return null;
            if (impossible) return "zeroD(ℝ)";
            return text("weightD(λ(t:ℝ).[0≤t∧t≤1]*(",initial,")*t^",alpha-1,
                        "*(1-t)^",beta-1,",lebesgueD())");
        }

        // Integrate the common parameter for each joint assignment of
        // the remaining distinct draws. The order of return fields is
        // unrelated to the order in which they were sampled.
        auto tuple = cast(TupleExp)result;
        auto fields = tuple ? tuple.e : [result];
        if (!fields.length || fields.length > 16 || tuple && fields.length < 2) return null;
        // The declared return type can widen each Boolean independently.
        // Keep the identity of the draw separate from the type of each use.
        auto targets = tupleFields(fd.ret,null);
        if (tuple && (!targets || targets.length != fields.length)) return null;
        int[] ids, active;
        import std.algorithm : canFind;
        foreach (i,field; fields) {
            if (isNumericTy(field.type) != NumericType.Bool ||
                !isNumericTy(tuple ? targets[i] : fd.ret)) return null;
            auto id = trial(field);
            if (id < 0) return null;
            ids ~= id;
            if (fixed[id] < 0 && !active.canFind(id)) active ~= id;
        }
        if (active.length > 7) return null;
        if (impossible) return "zeroD(" ~ typeName(fd.ret,null) ~ ")";
        string[] branches;
        foreach (mask; 0 .. 1U << active.length) {
            long s = alpha, f = beta;
            foreach (j,id; active) {
                fixed[id] = (mask >> j) & 1;
                if (fixed[id]) ++s; else ++f;
            }
            string[] row;
            foreach (i,id; ids) {
                auto value = fixed[id] ? "true" : "false";
                row ~= coerceValue(value,fields[i].type,tuple ? targets[i] : fd.ret,null);
            }
            auto point = tuple ? "(" ~ tupleValue(row) ~ ":" ~ typeName(fd.ret,null) ~ ")" : row[0];
            branches ~= text("scaleD(", initial/inverseBeta(s,f), ",δ(",point,"))");
        }
        string add(string[] xs) {
            if (xs.length == 1) return xs[0];
            return "addD(" ~ add(xs[0..$/2]) ~ "," ~ add(xs[$/2..$]) ~ ")";
        }
        return add(branches);
    }
}
