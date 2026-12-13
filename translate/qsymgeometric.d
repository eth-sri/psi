// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymgeometric;

import qsym.number : BigInt, Rational;

// The capitalized Expectation returns one point on every surviving path.
// Keep the mass of those paths for --nonormalize. A failed precondition
// and a valid parameter with an empty observation are distinct events.
enum GeometricStatistic { mean, variance }

struct GeometricMoments {
    string[2] value, weighted;
    string evidence, domain, failure;
    GeometricStatistic[] outputs;

    string project(string[] axes, bool expectation, bool cdf, bool pmf) const {
        import qsym.functional : unaryCall;
        import std.array : join;
        string[] terms;
        foreach (i,stat; outputs) {
            auto part = value[stat];
            terms ~= !part.length ? "0" : expectation ? weighted[stat] :
                cdf ? part ~ "≤" ~ axes[i] : pmf ? "[" ~ axes[i] ~ "=" ~ part ~ "]" :
                unaryCall("δ",part) ~ "[" ~ axes[i] ~ "]";
        }
        string tuple(string[] xs) { return xs.length==1 ? xs[0] : "(" ~ xs.join(",") ~ ")"; }
        if (!value[0].length) return expectation ? tuple(terms) : "0";
        auto result = expectation ? tuple(terms) : cdf ? "[" ~ terms.join("∧") ~ "]" : terms.join("·");
        if (!expectation && evidence != "1") result = evidence ~ "·" ~ result;
        if (!domain.length) return result;
        return "if " ~ domain ~ " then " ~ result ~ " else " ~ (expectation && terms.length==2 ? "(0,0)" : "0");
    }
}

struct GeometricInterval {
    BigInt lower, upper; // inclusive lower, exclusive upper
    bool bounded;

    void intersect(Rational bound, bool below, bool inclusive) {
        auto floor = bound.numerator/bound.denominator;
        if (!bound.integral && bound.numerator < 0) --floor;
        auto ceil = bound.integral ? floor : floor+1;
        if (below) {
            auto end = inclusive ? floor+1 : ceil;
            if (!bounded || end < upper) upper = end;
            bounded = true;
        } else {
            auto start = inclusive ? ceil : floor+1;
            if (start > lower) lower = start;
        }
    }

    // Write q=1-p and k=upper-lower. The unnormalized interval has
    // mass p Z(q), where Z(q)=q^lower (1-q^k)/(1-q). Under the
    // conditional law q^x/Z(q), D=q d/dq gives E[X]=D log Z and
    // Var[X]=D E[X]=q/p²-k² q^k/(1-q^k)². The latter also holds
    // at q=0 when lower=0 by continuity. For an infinite upper limit
    // both correction terms vanish since 0<=q<1.
    bool solve(string p, Rational rate, bool normalize, out GeometricMoments law) {
        import std.conv : text;
        auto empty = bounded && upper<=lower;
        auto count = upper-lower;
        auto one = Rational(1);
        if (!p.length) {
            if (rate<=Rational(0) || rate>one) {
                law.failure="1";
                return true;
            }
            auto q = one-rate;
            if (empty || (q.zero && lower>0)) {
                law.failure=normalize?"1":"0";
                return true;
            }
            Rational power(BigInt n) {
                auto x=q, value=one;
                for (auto k=n.toLong(); k; k>>=1) {
                    if (k&1) value=value*x;
                    if (k>1) x=x*x;
                }
                return value;
            }
            // Bound the size of the exact rational powers before expanding.
            if ((!normalize && lower>1024/q.words) || (bounded && count>1024/q.words)) return false;
            auto tail = bounded ? power(count) : Rational(0);
            auto mass = normalize ? one : power(lower)*(one-tail);
            auto mean = Rational(lower,BigInt(1))+q/rate;
            auto variance = q/(rate*rate);
            if (bounded) {
                auto k = Rational(count,BigInt(1));
                mean = mean-k*tail/(one-tail);
                variance = variance-k*k*tail/((one-tail)*(one-tail));
            }
            law.value = [mean.toString,variance.toString];
            law.weighted = [(mass*mean).toString,(mass*variance).toString];
            law.evidence = mass.toString;
            law.failure = "0";
            return true;
        }

        bool positive = lower>0;
        law.failure = normalize && empty ? "1" :
            "[" ~ p ~ "≤0∨1" ~ (normalize && positive ? "≤" : "<") ~ p ~ "]";
        if (empty) return true;
        law.domain = "0<" ~ p ~ "∧" ~ p ~ (positive ? "<1" : "≤1");
        auto q="(1-" ~ p ~ ")";
        string power(BigInt n) { return n==1 ? q : text(q,"^",n); }
        auto tail=bounded ? power(count) : null;
        auto retained=bounded ? "(1-" ~ tail ~ ")" : null;
        if (bounded && count==1) law.value = [text(lower),"0"];
        else {
            law.value[0] = (positive ? text(lower,"+") : "") ~ q ~ "/" ~ p;
            law.value[1] = q ~ "/" ~ p ~ "^2";
            if (bounded) {
                law.value[0] ~= text("-",count,"·",tail,"/",retained);
                law.value[1] ~= text("-",count*count,"·",tail,"/",retained,"^2");
            }
        }
        law.evidence="1";
        if (!normalize) {
            string[] factors;
            if (positive) factors~=power(lower);
            if (bounded) factors~=count==1 ? p : retained;
            if (factors.length) {
                import std.array : join;
                law.evidence=factors.join("·");
            }
        }
        foreach (i,v; law.value)
            law.weighted[i] = law.evidence=="1" || v=="0" ? v :
                v=="1" ? law.evidence : law.evidence ~ "·(" ~ v ~ ")";
        return true;
    }
}

mixin template QGeometricQueries() {
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : BuiltIn, isBuiltInCall, isPreludeCall;
    import astopt : noCheck, trace, deferIntegration;
    import qsymgeometric : GeometricMoments, GeometricInterval, GeometricStatistic;
    import qsym.number : Rational;

    bool geometricMoments(FunctionDef entry, bool normalize, out GeometricMoments law) {
        if (trace || deferIntegration || noCheck || entry.context || !entry.body_ ||
            entry.params.length>1 || entry.capturedDecls.length || entry.body_.s.length<2 ||
            entry.retNames.length<1 || entry.retNames.length>2) return false;
        auto body = entry.body_.s;
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        if (!ret || !ret.e) return false;

        bool same(Expression e, Declaration d) {
            auto id = cast(Identifier)observationOperand(e);
            return d && id && id.meaning && id.meaning.isSplitFrom(d);
        }
        string p, lowFailure, highFailure;
        Declaration param, sample;
        if (entry.params.length) {
            param = entry.params[0];
            if (isNumericTy(entry.params[0].vtype)!=NumericType.ℝ) return false;
            p = param.getName;
            foreach (name; entry.retNames) if (p==name) return false;
            lowFailure = p ~ "≤0";
            highFailure = "1<" ~ p;
        }
        GeometricInterval interval;
        bool restrict(Expression e) {
            auto b = cast(ABinaryExp)observationOperand(e);
            if (!b) return false;
            if (cast(AndThenExp)b || cast(AndExp)b) return restrict(b.e1) && restrict(b.e2);
            auto axis = sample ? sample : param;
            bool left = same(b.e1,axis);
            Rational cut;
            if ((!left && !same(b.e2,axis)) || !thresholdConstant(left ? b.e2 : b.e1,cut)) return false;
            if (sample && cast(EqExp)b) {
                interval.intersect(cut,true,true);
                interval.intersect(cut,false,true);
                return true;
            }
            bool less = !!cast(LtExp)b || !!cast(LeExp)b;
            if (!less && !cast(GtExp)b && !cast(GeExp)b) return false;
            bool below = left==less, inclusive = !!cast(LeExp)b || !!cast(GeExp)b;
            if (sample) interval.intersect(cut,below,inclusive);
            // Before the draw, accept support checks 0≤p (or 0<p)
            // and p≤1. No valid rate is lost. Outside that interval
            // rejection precedes the precondition, so errors there
            // have zero mass unless the result is normalized.
            else if (below && inclusive && cut==Rational(1)) highFailure = null;
            else if (!below && cut.zero) {
                if (lowFailure.length) lowFailure = inclusive ? p ~ "=0" : null;
            } else return false;
            return true;
        }
        Rational rate;
        size_t pos;
        for (; pos<body.length-1; ++pos) {
            auto s = unscopedStatement(body[pos]);
            if (auto obs=cast(ObserveExp)s) {
                if (!restrict(obs.e)) return false;
            } else {
                if (sample) break;
                auto def = cast(DefineExp)s;
                if (!def) return false;
                auto id = cast(Identifier)def.e1;
                auto call = cast(CallExp)observationOperand(def.e2);
                if (!id || !id.meaning || !call || isPreludeCall(call)!="geometric" ||
                    (param ? !same(call.arg,param) : !thresholdConstant(call.arg,rate))) return false;
                sample = id.meaning;
            }
        }
        if (!sample) return false;
        // Require the mean and centered square to observe the same
        // posterior. No assignments, observations or other effects may
        // occur between the two queries.
        Declaration[2] bindings;
        bool statistic(Expression e, out GeometricStatistic stat) {
            foreach (i,d; bindings) if (same(e,d)) {
                stat = cast(GeometricStatistic)i;
                return true;
            }
            auto query = cast(CallExp)observationOperand(e);
            if (!query || isBuiltInCall(query)!=BuiltIn.Expectation) return false;
            if (same(query.arg,sample)) {
                stat = GeometricStatistic.mean;
                return true;
            }
            auto square = cast(PowExp)observationOperand(query.arg);
            Rational exponent;
            if (!square || !thresholdConstant(square.e2,exponent) || exponent!=Rational(2)) return false;
            auto diff = cast(SubExp)observationOperand(square.e1);
            if (!diff || !same(diff.e1,sample) || !same(diff.e2,bindings[0])) return false;
            stat = GeometricStatistic.variance;
            return true;
        }
        for (; pos<body.length-1; ++pos) {
            auto def = cast(DefineExp)unscopedStatement(body[pos]);
            if (!def) return false;
            auto id = cast(Identifier)def.e1;
            GeometricStatistic stat;
            if (!id || !id.meaning || !statistic(def.e2,stat) || bindings[stat]) return false;
            bindings[stat] = id.meaning;
        }
        auto tuple = cast(TupleExp)observationOperand(ret.e);
        if (!!tuple != (entry.retNames.length==2)) return false;
        auto fields = tuple ? tuple.e : [ret.e];
        if (fields.length!=entry.retNames.length) return false;
        GeometricStatistic[] outputs;
        foreach (field; fields) {
            GeometricStatistic stat;
            if (!statistic(field,stat)) return false;
            outputs ~= stat;
        }
        if (!interval.solve(p,rate,normalize,law)) return false;
        law.outputs = outputs;
        if (param && !normalize) {
            auto failure = lowFailure ~ (lowFailure && highFailure ? "∨" : "") ~ highFailure;
            law.failure = failure.length ? "[" ~ failure ~ "]" : "0";
        }
        return true;
    }
}
