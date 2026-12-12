// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymconvolution;

mixin template QConvolution() {
    import qsym.number : Rational;
    import qsymcontinuous : ContinuousLaw;
    import samplefrom : Token;
    import std.conv : text;
    import std.array : join;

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

    // Only choose a presentation at the outer PSI return. Replacing a
    // distribution inside a qsym expression could change the evaluation of a
    // partial test, even if both presentations describe the same law.
    private string affineLaw(FunctionDef entry) {
        import ast.declaration, ast.expression, ast.type;
        import std.algorithm : all;
        if (isNumericTy(entry.ret) != NumericType.ℝ || !entry.body_.s.length) return null;

        // Each call adds an independent coordinate. A reference reuses the
        // existing coefficients, so x+x and two independent draws differ.
        // A zero variance entry denotes a uniform coordinate on [0,1].
        Rational[] variances;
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
                if (!size.constant || size.offset <= Rational(0) || variances.length >= 12) return false;
                variances ~= kind == Token.gauss ? size.offset : Rational(0);
                f = Form(a.offset, a.coefficients.dup);
                f.coefficients.length = variances.length;
                f.coefficients[$-1] = kind == Token.uniform ? size.offset : Rational(1);
            } else if (auto op = cast(ABinaryExp)e) {
                Form l, r;
                if (t == NumericType.Bool || !read(op.e1, l) || !read(op.e2, r)) return false;
                if (cast(AddExp)e) f = l.plus(r, Rational(1));
                else if (cast(SubExp)e) f = l.plus(r, Rational(-1));
                else if (cast(MulExp)e && l.constant) f = Form.init.plus(r, l.offset);
                else if (cast(MulExp)e && r.constant) f = Form.init.plus(l, r.offset);
                else if (cast(DivExp)e && r.constant && !r.offset.zero)
                    f = Form.init.plus(l, r.offset.inverse);
                else return false;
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
        Form result;
        if (!ret || !ret.e || !read(ret.e, result) || !variances.length) return null;

        auto low = result.offset, variance = Rational(0);
        Rational[] widths;
        foreach (i, c; result.coefficients) {
            if (c.zero) continue;
            if (!variances[i].zero) variance = variance + c*c*variances[i];
            else if (c < Rational(0)) { low = low + c; widths ~= -c; }
            else widths ~= c;
        }
        if (variance.zero) {
            if (!widths.length) return "δ((" ~ low.toString ~ ":ℝ))";
            return uniformSum(low, widths);
        }
        if (widths.length) return null;
        return ContinuousLaw(Token.gauss, "(" ~ low.toString ~ ")",
            "(" ~ variance.toString ~ ")").distribution("t");
    }
}
