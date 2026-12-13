// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymspecial;

import qsym.number : Rational;
import std.conv : text;

// Exact prelude samplers with concrete parameters. Empty results leave all
// checks, including a possible assertion failure, to the ordinary translator.
struct SpecialLaw {
    string kind;
    Rational a, b;

    static size_t arity(string name) {
        switch (name) {
            case "rayleigh", "chiSquared", "studentT": return 1;
            case "beta", "gamma", "cauchy", "weibull": return 2;
            default: return 0;
        }
    }

    static SpecialLaw checked(string name, Rational[] args) {
        if (!args.length || args.length != arity(name)) return SpecialLaw.init;
        auto a = args[0], b = args.length == 2 ? args[1] : Rational(0);
        if (a.words > 32 || b.words > 32 || b < Rational(0)) return SpecialLaw.init;
        if (name != "cauchy" && a < Rational(0)) return SpecialLaw.init;
        if (name == "gamma" && b.zero) return SpecialLaw.init;
        if (name == "chiSquared") {
            if (!a.integral) return SpecialLaw.init;
            // χ² with k degrees of freedom has shape k/2 and rate 1/2.
            return SpecialLaw("gamma",a/Rational(2),Rational(1)/Rational(2));
        }
        return SpecialLaw(name,a,b);
    }

    // At an integrable pole a density can be assigned the representative
    // zero for a terminal law. Inside a program a pointwise observation can
    // distinguish that choice, so only specialize nonsingular families there.
    bool singular() {
        bool pole(Rational x) { return !x.zero && x < Rational(1); }
        switch (kind) {
            case "beta": return !a.zero && !b.zero && (pole(a) || pole(b));
            case "gamma": return pole(a);
            case "weibull": return !a.zero && pole(b);
            default: return false;
        }
    }

    private static string power(string x, Rational p) {
        if (p.zero) return "1";
        if (p.one) return x;
        if (p < Rational(0)) return "(1/" ~ power(x,-p) ~ ")";
        if (p == Rational(1)/Rational(2)) return "sqrt(" ~ x ~ ")";
        return text("(",x,")^(",p,")");
    }

    // Γ(z+1) = z Γ(z). Evaluate small integer and half-integer constants
    // exactly without turning large shape parameters into giant factorials.
    private static string gamma(Rational z) {
        if (!(z+z).integral || z > Rational(128)) return text("tgamma((",z,"))");
        auto scale = Rational(1);
        while (z > Rational(1)) {
            z = z - Rational(1);
            scale = scale*z;
        }
        return text("(",scale,z.one ? "" : "*sqrt(π)",")");
    }

    private static string density(string score, string support = null) {
        if (support) score = "if " ~ support ~ " then " ~ score ~ " else 0";
        return "weightD(λ(t:ℝ)." ~ score ~ ",lebesgueD())";
    }

    // The square root of Gamma(n/2, 1/(2v)). At the origin choose
    // the right-hand limit, which is finite even for one degree of freedom.
    static string normalRadius(Rational v, uint n, out string moment) {
        auto h = Rational(n)/Rational(2), scale = text("(",v+v,")");
        moment = text("sqrt(",scale,")*",gamma(h+Rational(1)/Rational(2)),"/",gamma(h));
        return density(text("2*",power("t",Rational(n-1)),"*exp(-t^2/",scale,")/(",
                            power(scale,h),"*",gamma(h),")"),"0≤t");
    }

    string distribution() {
        enum zero = "δ((0:ℝ))", one = "δ((1:ℝ))";
        auto x = text("(",a,")"), y = text("(",b,")");
        switch (kind) {
            case "beta":
                if (a.zero && b.zero)
                    return "addD(scaleD(1/2," ~ zero ~ "),scaleD(1/2," ~ one ~ "))";
                if (a.zero) return zero;
                if (b.zero) return one;
                return density(text(gamma(a+b),"/(",gamma(a),"*",gamma(b),")*",
                                    power("t",a-Rational(1)),"*",power("(1-t)",b-Rational(1))),
                               (a < Rational(1) ? "0<t" : "0≤t") ~
                               (b < Rational(1) ? "∧t<1" : "∧t≤1"));
            case "gamma":
                if (a.zero) return zero;
                return density(text(power(y,a),"/",gamma(a),"*",power("t",a-Rational(1)),
                                    "*exp(-",y,"*t)"),singular ? "0<t" : "0≤t");
            case "cauchy":
                if (b.zero) return text("δ((",a,":ℝ))");
                return density(text(y,"/(π*(",y,"^2+(t-",x,")^2))"));
            case "rayleigh":
                if (a.zero) return zero;
                return density(text("t/",x,"*exp(-t^2/(2*",x,"))"),"0≤t");
            case "studentT":
                if (a.zero) return zero;
                auto h = a/Rational(2), k = h+Rational(1)/Rational(2);
                return density(text(gamma(k),"/(sqrt(π*",x,")*",gamma(h),")*",
                                    power("(1+t^2/" ~ x ~ ")",-k)));
            case "weibull":
                if (a.zero || b.zero) return zero;
                auto u = "(t/" ~ x ~ ")";
                return density(text(y,"/",x,"*",power(u,b-Rational(1)),"*exp(-",
                                    power(u,b),")"),singular ? "0<t" : "0≤t");
            default: return null;
        }
    }

    // First moments follow from the same gamma recurrence. A proper law
    // need not have a finite first moment (e.g. a nonsingular Cauchy).
    string mean() {
        switch (kind) {
            case "beta": return a.zero && b.zero ? "1/2" : (a/(a+b)).toString;
            case "gamma": return (a/b).toString;
            case "rayleigh": return text("sqrt((",a/Rational(2),")*π)");
            case "studentT": return a.zero || a > Rational(1) ? "0" : null;
            case "cauchy": return b.zero ? a.toString : null;
            case "weibull":
                return a.zero || b.zero ? "0" : text("(",a,")*",gamma(Rational(1)+b.inverse));
            default: return null;
        }
    }

    // If X ~ Gamma(a,b), then c/X has inverse gamma shape a and scale
    // bc, from the inverse derivative c/t² on t>0.
    string reciprocal(Rational c, out string moment) {
        if (kind != "gamma" || a.zero || c <= Rational(0)) return null;
        if (a > Rational(1)) moment = (b*c/(a-Rational(1))).toString;
        auto scale = text("(",b*c,")");
        return density(text(power(scale,a),"/",gamma(a),"*",power("t",-a-Rational(1)),
                            "*exp(-",scale,"/t)"),"0<t");
    }
}
