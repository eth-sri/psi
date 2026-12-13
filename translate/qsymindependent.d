// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymindependent;

mixin template QIndependentMoments() {
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : BuiltIn, isBuiltInCall, isPreludeCall;
    import astopt : trace, deferIntegration;
    import qsymcontinuous : ContinuousLaw;
    import qsym.number : Rational;
    import samplefrom : Token;
    import std.conv : text;

    string[] independentMeans;

    // The density at an isolated pole may be changed on a null set only
    // after the program has finished. For a product of independent
    // prelude laws, choose the same representatives as for a scalar
    // return. Require an exact permutation of the original draws.
    private string independentProduct(FunctionDef fd) {
        import qsymspecial : SpecialLaw;
        auto fields = fd.ret.isTupleTy;
        auto body = fd.body_.s;
        if (trace || deferIntegration || !fields || fields.length < 2 ||
            fields.length > 5 || !body.length) return null;
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        auto tuple = ret && ret.e ? cast(TupleExp)observationOperand(ret.e) : null;
        if (!tuple || tuple.e.length != fields.length) return null;
        SpecialLaw[] laws;
        size_t[Declaration] bindings;
        bool sample(Expression e) {
            auto draw = cast(CallExp)observationOperand(e);
            if (!draw || laws.length >= fields.length) return false;
            auto kind = isPreludeCall(draw);
            if (!SpecialLaw.arity(kind)) return false;
            auto args = cast(TupleExp)observationOperand(draw.arg);
            Rational[] values;
            foreach (arg; args ? args.e : [draw.arg]) {
                Rational c;
                if (!thresholdConstant(arg,c)) return false;
                values ~= c;
            }
            auto law = SpecialLaw.checked(kind,values);
            if (!law.kind.length) return false;
            laws ~= law;
            return true;
        }
        foreach (s; body[0..$-1]) {
            auto def = cast(DefineExp)unscopedStatement(s);
            auto id = def ? cast(Identifier)def.e1 : null;
            if (!id || !sample(def.e2)) return null;
            bindings[destination(id,def.replacements)] = laws.length-1;
        }
        string[] terms, means;
        bool[] used = new bool[fields.length];
        foreach (i,e; tuple.e) {
            if (fields[i] !is ℝ()) return null;
            size_t index;
            if (auto id = cast(Identifier)observationOperand(e)) {
                auto bound = id.meaning in bindings;
                if (!bound) return null;
                index = *bound;
            } else {
                if (!sample(e)) return null;
                index = laws.length-1;
            }
            if (used[index]) return null;
            used[index] = true;
            terms ~= text("draw",index);
            means ~= laws[index].mean;
        }
        import std.array : join;
        auto result = "δ(" ~ terms.join(",") ~ ")";
        foreach_reverse (i,law; laws)
            result = text("bindD(",law.distribution,",λ(draw",i,":ℝ).",result,")");
        import std.algorithm : all;
        if (means.all!(m => m.length != 0)) independentMeans = means;
        hasNormalizedDensity = true;
        return result;
    }

    // Evaluate a terminal Expectation by integrating independent coordinates.
    // A conditional uniform is an affine map of a fresh unit uniform, even
    // if its endpoints coincide. The map can depend on earlier coordinates.
    // This fragment has finite absolute moments of every order, so the
    // discrete coordinates can be integrated first. Leave the integrations
    // themselves to qsym and preserve the likelihood of any observations.
    private string independentMoment(FunctionDef fd) {
        auto body = fd.body_.s;
        if (trace || deferIntegration || !body.length || fd.ret !is ℝ()) return null;
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        if (!ret || !ret.e) return null;
        auto query = cast(CallExp)observationOperand(ret.e);
        if (!query || isBuiltInCall(query) != BuiltIn.Expectation) return null;
        struct Source {
            string variable, law;
            bool discrete;
            Rational rate, threshold;
        }
        struct Value {
            string term;
            bool nonnegative;
            int source = -1;
        }
        Source[] axes;
        Value[Declaration] values;
        Value lookup(Identifier id) {
            for (auto d = id.meaning; d; d = d.splitFrom)
                if (auto value = d in values) return *value;
            return Value.init;
        }
        Value draw(string law, bool positive, bool discrete=false, Rational rate=Rational.init) {
            auto name = text("coord", axes.length, "X");
            auto index = cast(int)axes.length;
            axes ~= Source(name,law,discrete,rate);
            return Value(discrete ? "(" ~ name ~ ":ℝ)" : name,positive,index);
        }
        uint budget = 128;
        string literal(Rational q) { return text("(",q,":ℝ)"); }
        Value read(Expression e) {
            if (!budget || axes.length >= 8) return Value.init;
            --budget;
            e = observationOperand(e);
            if (auto id = cast(Identifier)e) return lookup(id);
            Rational q;
            if (thresholdConstant(e,q)) return Value(literal(q),q>=Rational(0));
            if (auto call = cast(CallExp)e) {
                auto name = isPreludeCall(call);
                if (name == "abs") {
                    auto arg = read(call.arg);
                    return arg.term ? Value("abs(" ~ arg.term ~ ")",true) : Value.init;
                }
                if (name == "geometric" || name == "exponential") {
                    if (!thresholdConstant(call.arg,q) || q <= Rational(0)) return Value.init;
                    if (name == "exponential")
                        return draw(ContinuousLaw(Token.exponential,literal(q)).distribution("z"),true,false,q);
                    if (q > Rational(1)) return Value.init;
                    if (q.one) return Value(literal(Rational(0)),true);
                    return draw(text("sumD(λ(k:ℕ).scaleD(",literal(q),"*",
                                     literal(Rational(1)-q),"^k,δ(k)))"),true,true);
                }
                auto args = cast(TupleExp)observationOperand(call.arg);
                if (!args || args.e.length != 2) return Value.init;
                Rational a,b;
                if (thresholdConstant(args.e[0],a) && thresholdConstant(args.e[1],b)) {
                    if (name == "gauss" && b>=Rational(0))
                        return draw(ContinuousLaw(Token.gauss,literal(a),literal(b)).distribution("z"),false);
                    if (name == "uniform" && b>=a)
                        return draw(ContinuousLaw(Token.uniform,literal(a),literal(b)).distribution("z"),a>=Rational(0));
                } else if (name == "uniform" && thresholdConstant(args.e[0],a) && a.zero) {
                    auto width = read(args.e[1]);
                    if (width.nonnegative) {
                        auto unit = draw(ContinuousLaw(Token.uniform,"0","1").distribution("z"),true);
                        return Value("(" ~ width.term ~ "*" ~ unit.term ~ ")",true);
                    }
                }
                return Value.init;
            }
            auto op = cast(ABinaryExp)e;
            if (!op) return Value.init;
            auto left = read(op.e1);
            if (!left.term) return Value.init;
            if (cast(PowExp)op && thresholdConstant(op.e2,q) && q.small && q.integer>0 && q.integer<=8)
                return Value(text("(",left.term,"^",q,")"),left.nonnegative || !(q.integer&1));
            auto symbol = cast(AddExp)op ? "+" : cast(MulExp)op ? "*" : cast(SubExp)op ? "-" : null;
            if (!symbol) return Value.init;
            auto right = read(op.e2);
            if (!right.term || left.term.length+right.term.length > 4096) return Value.init;
            return Value("(" ~ left.term ~ symbol ~ right.term ~ ")",
                         symbol != "-" && left.nonnegative && right.nonnegative);
        }
        // Repeated lower cuts on one exponential retain the strongest cut.
        // Its residual life is exponential with the same rate.
        bool condition(Expression e) {
            auto op = cast(ABinaryExp)observationOperand(e);
            if (!op) return false;
            if (cast(AndThenExp)op || cast(AndExp)op) return condition(op.e1) && condition(op.e2);
            bool direct = cast(GtExp)op || cast(GeExp)op;
            if (!direct && !cast(LtExp)op && !cast(LeExp)op) return false;
            auto id = cast(Identifier)observationOperand(direct ? op.e1 : op.e2);
            Rational threshold;
            if (!id || !thresholdConstant(direct ? op.e2 : op.e1,threshold)) return false;
            auto index = lookup(id).source;
            if (index < 0 || axes[index].rate.zero) return false;
            if (threshold>axes[index].threshold) axes[index].threshold=threshold;
            return true;
        }
        foreach (s; body[0..$-1]) {
            auto stmt = unscopedStatement(s);
            if (auto o = cast(ObserveExp)stmt) {
                if (!condition(o.e)) return null;
                continue;
            }
            if (auto discard = cast(ForgetExp)stmt) {
                if (discard.val) return null;
                continue;
            }
            auto d = cast(DefineExp)stmt;
            if (!d) return null;
            Expression[] lhs = [d.e1], rhs = [d.e2];
            if (auto tuple = cast(TupleExp)d.e1) {
                auto terms = cast(TupleExp)observationOperand(d.e2);
                if (!terms || tuple.e.length != terms.e.length) return null;
                lhs = tuple.e;
                rhs = terms.e;
            }
            foreach (i,l; lhs) {
                auto id = cast(Identifier)l;
                auto v = read(rhs[i]);
                if (!id || !v.term) return null;
                values[destination(id,d.replacements)] = v;
            }
        }
        auto moment = read(query.arg).term;
        if (!moment || axes.length < 2) return null;
        Rational cost;
        foreach (axis; axes) if (!axis.threshold.zero) {
            import std.string : replace;
            moment = moment.replace(axis.variable,"(" ~ axis.variable ~ "+" ~ literal(axis.threshold) ~ ")");
            cost = cost + axis.rate*axis.threshold;
        }
        foreach (discrete; [true,false]) foreach (axis; axes) if (axis.discrete == discrete)
            moment = "massD(weightD(λ(" ~ axis.variable ~ (discrete ? ":ℕ)." : ":ℝ).") ~
                     moment ~ "," ~ axis.law ~ "))";
        auto result = "δ(" ~ moment ~ ")";
        return cost.zero ? result : "scaleD(exp(-" ~ literal(cost) ~ ")," ~ result ~ ")";
    }
}
