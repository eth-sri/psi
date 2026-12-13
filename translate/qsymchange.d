// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymchange;

mixin template QChangeOfVariables() {
    import qsym.number : Rational;
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : isPreludeCall;

    // Strictly monotone transforms of one atomless uniform. The forward
    // pass proves the domain of every intermediate value, even if a later
    // definition does not use it. An endpoint with log(0) or 1/0 has zero
    // probability. No constant, degenerate or mixed law can enter this path.
    private string monotoneUniform(FunctionDef entry) {
        import std.typecons : Nullable;
        enum Transform { affine, exponential, logarithm, power, reciprocal }
        static struct Step {
            Transform op;
            string parameter;
            Rational scale, shift;
        }
        static struct Value {
            string constant; // empty for a varying value
            bool exact;
            Rational number;
            bool positive;
            // A strictly monotone map stays strictly between its endpoint
            // bounds in the interior. Keep either bound when the other is unknown.
            Nullable!Rational lo, hi;
            bool above(long n) { return !lo.isNull && lo.get >= Rational(n); }
            bool below(long n) { return !hi.isNull && hi.get <= Rational(n); }
            Step[] steps;
        }
        bool number(Rational n, out Value v) {
            if (n.words > 32) return false;
            v = Value("(" ~ n.toString ~ ")",true,n,n > Rational(0));
            return true;
        }
        // y = scale*x + shift. Negative scales exchange the bounds, and
        // scale zero collapses an interval to an atom, with no inverse.
        bool affine(Value x, Rational scale, Rational shift, out Value v) {
            if (x.exact) return number(scale*x.number+shift,v);
            if (x.constant.length || scale.zero) return false;
            if (scale < Rational(0)) {
                import std.algorithm : swap;
                swap(x.lo,x.hi);
            }
            if (!x.lo.isNull) v.lo = scale*x.lo.get+shift;
            if (!x.hi.isNull) v.hi = scale*x.hi.get+shift;
            if (x.steps.length && x.steps[$-1].op == Transform.affine) {
                auto previous = x.steps[$-1];
                x.steps = x.steps[0..$-1];
                shift = scale*previous.shift+shift;
                scale = scale*previous.scale;
            }
            if (scale.words > 32 || shift.words > 32) return false;
            v.steps = x.steps ~ Step(Transform.affine,null,scale,shift);
            return v.steps.length <= 8;
        }

        // Divide affine functions of the same varying quantity. If
        // A = m*B + k, then A/B = m + k/B. A zero k is a point mass.
        Step linearPart(ref Step[] steps) {
            if (!steps.length || steps[$-1].op != Transform.affine)
                return Step(Transform.affine,null,Rational(1));
            auto last = steps[$-1];
            steps = steps[0..$-1];
            return last;
        }
        bool quotient(Value a, Value b, out Value v) {
            Rational shift, scale = Rational(1);
            if (!a.constant.length) {
                auto left = a.steps, right = b.steps;
                auto p = linearPart(left), q = linearPart(right);
                if (left != right) return false;
                shift = p.scale/q.scale;
                scale = p.shift-shift*q.shift;
                if (scale.zero) return false;
                a = Value("(1)",true,Rational(1),true);
            }
            if (b.below(0)) {
                Value positive;
                if (!affine(b,Rational(-1),Rational(0),positive)) return false;
                b = positive;
                scale = -scale;
            }
            if (!a.positive || !b.above(0)) return false;
            Value inverse;
            inverse.steps = b.steps ~ Step(Transform.reciprocal,a.constant);
            inverse.lo = Rational(0);
            if (a.exact && !b.hi.isNull) inverse.lo = a.number/b.hi.get;
            if (a.exact && b.lo.get > Rational(0)) inverse.hi = a.number/b.lo.get;
            if (scale.one && shift.zero) {
                v = inverse;
                return v.steps.length <= 8;
            }
            return affine(inverse,scale,shift,v);
        }

        Value[Declaration] locals;
        string lower, upper;
        bool read(Expression expr, out Value v) {
            auto e = observationOperand(expr);
            auto ty = isNumericTy(e.type);
            if (!ty || ty > NumericType.ℝ) return false;
            if (auto ann = cast(TypeAnnotationExp)e)
                return isNumericTy(ann.e.type) <= ty && read(ann.e,v);
            if (auto id = cast(Identifier)e) {
                auto item = id.meaning in locals;
                if (!item) return false;
                v = *item;
                return true;
            }
            if (auto literal = cast(LiteralExp)e) {
                auto n = observedScalar(literal,null);
                return n.constant && number(n.value,v);
            }
            if (ty == NumericType.Bool) return false;
            Value a, b;
            if (auto call = cast(CallExp)e) {
                auto name = isPreludeCall(call);
                if (name == "uniform") {
                    auto args = cast(TupleExp)call.arg;
                    if (!args || args.e.length != 2 || !read(args.e[0],a) || !read(args.e[1],b)) return false;
                    if (lower.length || !a.exact || !(b.exact ? a.number < b.number : a.number.zero && b.positive))
                        return false;
                    lower = a.constant;
                    upper = b.constant;
                    v.lo = a.number;
                    if (b.exact) v.hi = b.number;
                    return true;
                }
                if ((name != "log" && name != "exp") || !read(call.arg,a)) return false;
                auto log = name == "log";
                if (a.constant.length) {
                    if (a.constant.length > 512 || (log && !a.positive)) return false;
                    v.constant = name ~ "(" ~ a.constant ~ ")";
                    v.positive = !log || (a.exact && a.number > Rational(1));
                    return true;
                }
                if (log) {
                    if (!a.above(0)) return false;
                    if (a.above(1)) v.lo = Rational(0);
                    if (a.below(1)) v.hi = Rational(0);
                } else {
                    v.lo = Rational(a.above(0) ? 1 : 0);
                    if (a.below(0)) v.hi = Rational(1);
                }
                v.steps = a.steps ~ Step(log ? Transform.logarithm : Transform.exponential);
            } else if (auto neg = cast(UMinusExp)e) {
                return read(neg.e,a) && affine(a,Rational(-1),Rational(0),v);
            } else if (auto op = cast(ABinaryExp)e) {
                if (!read(op.e1,a) || !read(op.e2,b)) return false;
                if (cast(AddExp)e || cast(SubExp)e) {
                    auto sign = Rational(cast(AddExp)e ? 1 : -1);
                    if (b.exact) return affine(a,Rational(1),sign*b.number,v);
                    if (a.exact) return affine(b,sign,a.number,v);
                }
                if (cast(MulExp)e) {
                    if (b.exact) return affine(a,b.number,Rational(0),v);
                    if (a.exact) return affine(b,a.number,Rational(0),v);
                }
                if (cast(DivExp)e && b.exact && !b.number.zero && (a.exact || !a.constant.length))
                    return affine(a,b.number.inverse,Rational(0),v);
                if (cast(DivExp)e && a.positive && b.positive) {
                    if (a.constant.length + b.constant.length > 512) return false;
                    v = Value("(" ~ a.constant ~ "/" ~ b.constant ~ ")",false,Rational(0),true);
                    return true;
                }
                if (cast(PowExp)e && a.exact && a.number > Rational(1) && !b.constant.length) {
                    v.steps = b.steps ~ Step(Transform.power,"log(" ~ a.constant ~ ")");
                    v.lo = Rational(b.above(0) ? 1 : 0);
                    if (b.below(0)) v.hi = Rational(1);
                } else if (cast(DivExp)e && !b.constant.length) return quotient(a,b,v);
                else return false;
            } else return false;
            return v.steps.length <= 8;
        }

        auto body = entry.body_.s;
        foreach (s; body[0..$-1]) {
            if (!updateCoordinate(unscopedStatement(s),locals,&read)) return null;
        }
        auto ret = cast(ReturnExp)unscopedStatement(body[$-1]);
        Value result;
        if (!ret || !ret.e || !read(ret.e,result) || !result.steps.length) return null;

        // Walk back to the original sample, multiplying absolute inverse
        // derivatives. Guard each partial inverse before using its value.
        string x = "t", jacobian = "1", guard, tail;
        foreach_reverse (s; result.steps) {
            if (s.op != Transform.logarithm && s.op != Transform.affine) {
                guard ~= "(if 0<" ~ x ~ " then ";
                tail ~= " else 0)";
            }
            final switch (s.op) with (Transform) {
                case affine:
                    if (!s.shift.zero) x = "(" ~ x ~ "-(" ~ s.shift.toString ~ "))";
                    if (!s.scale.one) {
                        auto inverse = s.scale.inverse;
                        x = "((" ~ inverse.toString ~ ")*" ~ x ~ ")";
                        if (inverse < Rational(0)) inverse = -inverse;
                        if (!inverse.one) jacobian ~= "*(" ~ inverse.toString ~ ")";
                    }
                    break;
                case exponential, power:
                    jacobian ~= "/" ~ x;
                    x = "log(" ~ x ~ ")";
                    if (s.op == power) {
                        jacobian ~= "/" ~ s.parameter;
                        x = "(" ~ x ~ "/" ~ s.parameter ~ ")";
                    }
                    break;
                case logarithm:
                    x = "exp(" ~ x ~ ")";
                    jacobian ~= "*" ~ x;
                    break;
                case reciprocal:
                    jacobian ~= "*" ~ s.parameter ~ "/" ~ x ~ "^2";
                    x = "(" ~ s.parameter ~ "/" ~ x ~ ")";
                    break;
            }
        }
        return "weightD(λ(t:ℝ)." ~ guard ~ "[" ~ lower ~ "≤" ~ x ~ "∧" ~ x ~ "≤" ~ upper ~ "]*(" ~
            jacobian ~ ")/(" ~ upper ~ "-" ~ lower ~ ")" ~ tail ~ ",lebesgueD())";
    }
}
