// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymconvolution;

mixin template QConvolution() {
    import qsym.number : Rational;
    import qsymcontinuous : ContinuousLaw;
    import samplefrom : Token;
    import std.conv : text;
    import std.array : join;

    // A polynomial moment can be easier to integrate before changing
    // variables. Keep its original pushforward for those queries.
    bool preferPushforward;
    bool hasNormalizedDensity;

    // The offsets of independent U(0,width[i]) add to 'low'. The density
    // on [low,high] is the (n-1)st truncated power at low differenced once
    // by each width and divided by (n-1)! times the product of the widths.
    // Collect equal knots before emitting. Explicit compact support keeps the
    // individual integrals finite even when the polynomial tails cancel.
    private static string uniformSum(Rational low, Rational[] widths) {
        if (widths.length == 1)
            return ContinuousLaw(Token.uniform, "(" ~ low.toString ~ ")",
                "(" ~ (low + widths[0]).toString ~ ")").distribution("t");
        struct Knot { Rational position; long coefficient; }
        auto knots = [Knot(low, 1)];
        auto high = low, denominator = Rational(1);
        foreach (i, width; widths) {
            high = high + width;
            denominator = denominator * width;
            if (i) denominator = denominator * Rational(i);
            auto previous = knots.dup;
            foreach (k; previous) {
                auto shifted = k.position + width;
                size_t j;
                while (j < knots.length && knots[j].position != shifted) ++j;
                if (j == knots.length) {
                    if (knots.length == 32) return null;
                    knots ~= Knot(shifted, 0);
                }
                knots[j].coefficient -= k.coefficient;
            }
        }
        string[] terms;
        foreach (k; knots) {
            if (!k.coefficient || k.position == high) continue;
            auto x = "(" ~ k.position.toString ~ ")";
            terms ~= text("(", k.coefficient, ")*[", x, "≤t∧t≤(", high, ")]*(t-", x, ")^", widths.length - 1);
        }
        return "weightD(λ(t:ℝ).(" ~ terms.join("+") ~ ")/(" ~ denominator.toString ~ "),lebesgueD())";
    }

    // A unit uniform U has -log(U) ~ Exponential(1). The negative log
    // of the product of n independent unit uniforms is therefore Gamma(n,1).
    // Changing variables back leaves (-log u)^(n-1)/(n-1)! on (0,1].
    // Reusing one draw twice gives U² instead, with inverse derivative
    // 1/(2 sqrt u). Keep the singularity at zero outside the active arm.
    private static string uniformProduct(Rational scale, uint count, bool square) {
        auto u = "(t/(" ~ scale.toString ~ "))";
        auto denominator = scale < Rational(0) ? -scale : scale;
        string density;
        if (square) {
            density = "1/(2*sqrt(" ~ u ~ "))";
        } else {
            foreach (i; 1 .. count) denominator = denominator * Rational(i);
            density = text("(-log(", u, "))^", count - 1);
        }
        return "weightD(λ(t:ℝ).if 0<" ~ u ~ "∧" ~ u ~ "≤1 then " ~ density ~
            "/(" ~ denominator.toString ~ ") else 0,lebesgueD())";
    }

    // A sum of n independent centered Gaussian squares, each scaled to
    // variance v, has Gamma(n/2,2v) law. Evaluate Γ(n/2) by recurrence
    // from Γ(1)=1 or Γ(1/2)=sqrt(π), leaving the origin outside the mask.
    private static string squaredNormals(Rational v, uint n) {
        auto scale = Rational(2) * v;
        auto u = "(t/(" ~ scale.toString ~ "))";
        Rational denominator = scale;
        for (uint j = n; j > 2; j -= 2)
            denominator = denominator * Rational(j-2) / Rational(2);
        auto power = n % 2 ? n/2 : n/2-1;
        auto factor = power ? text("*",u,"^",power) : "";
        if (n % 2) factor ~= "/sqrt(π*" ~ u ~ ")";
        return text("weightD(λ(t:ℝ).if 0<t then exp(-",u,")",factor,
                    "/(",denominator,") else 0,lebesgueD())");
    }

    // Convolution with U(0,width) is the difference of the two normal
    // CDFs divided by width. The two constant halves cancel.
    private static string normalUniform(Rational mean, Rational variance, Rational width) {
        auto sigma = text("sqrt((", Rational(2) * variance, "))");
        string erf(Rational x) { return text("erf((t-(", x, "))/", sigma, ")"); }
        return text("weightD(λ(t:ℝ).(", erf(mean), "-", erf(mean + width),
                    ")/(", Rational(2) * width, "),lebesgueD())");
    }

    // Only choose a presentation at the outer PSI return. Replacing a
    // distribution inside a qsym expression could change the evaluation of a
    // partial test, even if both presentations describe the same law.
    private string continuousReturnLaw(FunctionDef entry) {
        import ast.declaration, ast.expression, ast.type;
        import astopt : trace, deferIntegration;
        if (deferIntegration || trace) return null;
        import core.bitop : popcnt;
        import std.algorithm : all;
        if (isNumericTy(entry.ret) != NumericType.ℝ || !entry.body_.s.length) return null;

        // Each call adds an independent coordinate. A reference reuses the
        // existing coefficients, so x+x and two independent draws differ.
        // A unit uniform gets one bit. A derived product carries the union
        // of its sources, so overlapping factors cannot pass as independent.
        struct Axis {
            Rational variance; // positive for Gaussian noise
            uint uniforms;
            bool square;
            uint gaussianSquare; // one bit for the original Gaussian draw
        }
        Axis[] axes;
        struct Form {
            Rational offset;
            Rational[] coefficients;
            bool constant() { return coefficients.all!(c => c.zero); }
            Rational at(size_t i) { return i < coefficients.length ? coefficients[i] : Rational(0); }
            Form plus(Form b, Rational factor) {
                import std.algorithm : max;
                auto result = Form(offset + factor * b.offset);
                result.coefficients = new Rational[max(coefficients.length, b.coefficients.length)];
                foreach (i, ref c; result.coefficients) c = at(i) + factor * b.at(i);
                return result;
            }
        }
        // A single scaled uniform or product, with no translation.
        bool factors(Form v, out uint mask, out Rational scale) {
            if (!v.offset.zero) return false;
            foreach (i, c; v.coefficients) if (!c.zero) {
                if (mask || !axes[i].uniforms || axes[i].square) return false;
                mask = axes[i].uniforms;
                scale = c;
            }
            return mask != 0;
        }
        // A pure centered Gaussian coordinate. Keep its identity so a
        // repeated square cannot be counted as another independent draw.
        bool gaussian(Form v, out uint source, out Rational scale) {
            if (!v.offset.zero) return false;
            foreach (i, c; v.coefficients) if (!c.zero) {
                if (source || axes[i].variance.zero) return false;
                source = 1u << i;
                scale = c;
            }
            return source != 0;
        }
        bool appendAxis(ref Form f, Axis axis, Rational scale) {
            if (axes.length >= 12 || scale.words > 32) return false;
            axes ~= axis;
            f.coefficients = f.coefficients.dup;
            f.coefficients.length = axes.length;
            f.coefficients[$-1] = scale;
            return true;
        }

        Form[Declaration] locals;
        bool read(Expression e, out Form f) {
            e = observationOperand(e);
            auto t = isNumericTy(e.type);
            if (!t || t > NumericType.ℝ) return false;
            if (auto l = cast(LiteralExp)e) {
                auto value = observedScalar(l, null);
                if (!value.constant) return false;
                f.offset = value.value;
            } else if (auto id = cast(Identifier)e) {
                auto v = id.meaning in locals;
                if (!v) return false;
                f = *v;
            } else if (auto ann = cast(TypeAnnotationExp)e) {
                return isNumericTy(ann.e.type) <= t && read(ann.e, f);
            } else if (auto neg = cast(UMinusExp)e) {
                Form a;
                if (!read(neg.e, a)) return false;
                f = Form.init.plus(a, Rational(-1));
            } else if (auto call = cast(CallExp)e) {
                auto kind = continuousKind(call);
                if (kind != Token.uniform && kind != Token.gauss) return false;
                auto args = cast(TupleExp)call.arg;
                Form a, b;
                if (!args || args.e.length != 2 || !read(args.e[0], a) || !read(args.e[1], b)) return false;
                auto size = kind == Token.uniform ? b.plus(a, Rational(-1)) : b;
                if (kind == Token.gauss) {
                    if (!size.constant || size.offset <= Rational(0)) return false;
                    f = a;
                    return appendAxis(f, Axis(size.offset), Rational(1));
                }
                uint fresh = 1u << axes.length;
                if (size.constant && size.offset > Rational(0)) {
                    // Use -w U for Uniform(-w,0), a useful orientation when
                    // multiplying it by another independent uniform.
                    bool reverse = b.constant && b.offset.zero;
                    f = reverse ? b : a;
                    return appendAxis(f, Axis(Rational(0), fresh), reverse ? -size.offset : size.offset);
                }
                // Uniform(0,X) with X ≥ 0 is X U, including the atom when X = 0.
                uint mask;
                Rational scale;
                if (!a.constant || !a.offset.zero || !factors(b, mask, scale) || scale < Rational(0))
                    return false;
                return appendAxis(f, Axis(Rational(0), mask | fresh), scale);
            } else if (auto op = cast(ABinaryExp)e) {
                Form l, r;
                if (t == NumericType.Bool || !read(op.e1, l) || !read(op.e2, r)) return false;
                if (cast(AddExp)e) f = l.plus(r, Rational(1));
                else if (cast(SubExp)e) f = l.plus(r, Rational(-1));
                else if (cast(MulExp)e && l.constant) f = Form.init.plus(r, l.offset);
                else if (cast(MulExp)e && r.constant) f = Form.init.plus(l, r.offset);
                else if (cast(DivExp)e && r.constant && !r.offset.zero)
                    f = Form.init.plus(l, r.offset.inverse);
                else if (cast(MulExp)e || (cast(PowExp)e && r.constant && r.offset == Rational(2))) {
                    if (cast(PowExp)e) r = l;
                    uint a, b;
                    Rational x, y;
                    if (!preferPushforward && gaussian(l,a,x) && gaussian(r,b,y) && a == b) {
                        import core.bitop : bsf;
                        auto source = Axis(Rational(0),0,false,a);
                        return appendAxis(f,source,x*y*axes[bsf(a)].variance);
                    }
                    if (!factors(l, a, x) || !factors(r, b, y)) return false;
                    bool square = a == b && popcnt(a) == 1;
                    if ((a & b) && !square) return false;
                    return appendAxis(f, Axis(Rational(0), a | b, square), x * y);
                } else return false;
            } else return false;
            return f.offset.words <= 32 && f.coefficients.all!(c => c.words <= 32);
        }

        auto body = entry.body_.s;
        foreach (s; body[0..$-1]) {
            auto d = cast(DefineExp)unscopedStatement(s);
            if (!d) return null;
            auto id = cast(Identifier)d.e1;
            Form value;
            if (!id || !id.meaning || !read(d.e2, value)) return null;
            locals[destination(id, d.replacements)] = value;
        }
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        if (!ret || !ret.e) return null;
        import ast.semantic_ : isPreludeCall;
        auto transform = cast(CallExp)observationOperand(ret.e);
        bool exponential = !preferPushforward && transform && isPreludeCall(transform) == "exp";
        Form result;
        if (!read(exponential ? transform.arg : ret.e, result) || !axes.length) return null;

        auto low = result.offset, variance = Rational(0), squareVariance = Rational(0);
        uint squares;
        Rational[] widths;
        foreach (i, c; result.coefficients) {
            if (c.zero) continue;
            auto axis = axes[i];
            if (axis.gaussianSquare) {
                if (c <= Rational(0) || (squares & axis.gaussianSquare) ||
                    (squares && squareVariance != c)) return null;
                squares |= axis.gaussianSquare;
                squareVariance = c;
                continue;
            }
            if (axis.square || popcnt(axis.uniforms) > 1) {
                if (exponential) return null;
                // Only the law of this product alone is known. It need not
                // be independent of any of the other coordinates.
                if (!result.offset.zero || !result.coefficients[0..i].all!(x => x.zero) ||
                    !result.coefficients[i+1..$].all!(x => x.zero)) return null;
                return uniformProduct(c, popcnt(axis.uniforms), axis.square);
            }
            if (!axis.variance.zero) variance = variance + c*c*axis.variance;
            else if (c < Rational(0)) { low = low + c; widths ~= -c; }
            else widths ~= c;
        }
        if (squares) {
            if (exponential || !low.zero || !variance.zero || widths.length) return null;
            hasNormalizedDensity = true;
            return squaredNormals(squareVariance,popcnt(squares));
        }
        if (exponential) {
            if (widths.length || variance.zero) return null;
            auto normal = ContinuousLaw(Token.gauss, "(" ~ low.toString ~ ")",
                "(" ~ variance.toString ~ ")");
            hasNormalizedDensity = true;
            return "weightD(λ(t:ℝ).if 0<t then " ~ normal.weight("log(t)") ~ "/t else 0,lebesgueD())";
        }
        if (variance.zero) {
            if (!widths.length) return "δ((" ~ low.toString ~ ":ℝ))";
            return uniformSum(low, widths);
        }
        if (!preferPushforward && widths.length == 1) {
            hasNormalizedDensity = true;
            return normalUniform(low,variance,widths[0]);
        }
        if (widths.length) return null;
        return ContinuousLaw(Token.gauss, "(" ~ low.toString ~ ")",
            "(" ~ variance.toString ~ ")").distribution("t");
    }
}
