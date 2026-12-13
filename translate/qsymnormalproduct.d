// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymnormalproduct;

import qsym.number : Rational;
import std.conv : text;

// Terminal projections only. The underlying kernel keeps its Gaussian and
// uniform draws: neither Bessel K nor E1 is a primitive in qsym source.
struct NormalProduct {
    private Rational v; // Var(X) Var(Y), or Var(X) for a uniform multiplier
    private Rational covariance;
    private Rational a,b; // a=b=0 for two Gaussians
    private Rational shift;

    static NormalProduct normals(Rational xx, Rational xy, Rational yy) {
        auto v = xx*yy;
        if (v<=xy*xy || v.words>64 || xy.words>64) return NormalProduct.init;
        return NormalProduct(v,xy);
    }

    static NormalProduct uniform(Rational variance, Rational lo, Rational hi) {
        import std.algorithm : swap;
        if (variance<=Rational(0) || variance.words>64 || lo==hi) return NormalProduct.init;
        if (hi<lo) swap(lo,hi);
        // Reflect an entirely negative or symmetric interval, using X ≡ -X.
        if (hi<=Rational(0)) { swap(lo,hi); lo = -lo; hi = -hi; }
        if (lo == -hi) lo = Rational(0);
        return NormalProduct(variance,Rational(0),lo,hi);
    }

    bool active() { return !v.zero; }
    bool mixed() { return !b.zero; }
    Rational mean() { return shift+covariance; }

    NormalProduct affine(Rational c, Rational offset) {
        return NormalProduct(v*c*c,covariance*c,a,b,offset);
    }

    private static string times(Rational c, string term) {
        return c.one ? term : c==Rational(-1) ? "-" ~ term : text(c,"·",term);
    }

    // For z = XY and d = Var(X)Var(Y) - Cov(X,Y)² > 0, substitute
    // y = z/x in the centered bivariate normal density. The Jacobian
    // 1/|x| gives K_0(t) = 1/2 ∫₀^∞ exp(-(u+t²/u)/2) du/u.
    private string gaussianDensity(string z) {
        auto d = v-covariance*covariance;
        auto argument = shift.zero ? "abs(" ~ z ~ ")" : "abs" ~ z;
        auto scale2 = v/(d*d);
        if (!scale2.one) argument = text("sqrt(",scale2,")·",argument);
        auto result = "besselK(0," ~ argument ~ ")";
        if (!covariance.zero)
            result = "exp(" ~ times(covariance/d,z) ~ ")·" ~ result;
        return result ~ (d.one ? "/π" : text("/(π·sqrt(",d,"))"));
    }

    // Conditional on U=u the scale is |u| sqrt(v). Away from z=0
    // an antiderivative of exp(-z²/(2vu²))/|u| in u is
    // sign(u) E1(z²/(2vu²))/2, with limit zero from either side at u=0.
    private string uniformDensity(string z) {
        string endpoint(Rational u) {
            auto denominator = Rational(2)*v*u*u;
            return "E1(" ~ z ~ "^2" ~ (denominator.one ? "" :
                denominator.integral ? "/" ~ denominator.toString : text("/(",denominator,")")) ~ ")";
        }
        auto integral = endpoint(b);
        if (!a.zero) integral = "(" ~ integral ~ (a<Rational(0) ? "+" : "-") ~ endpoint(a) ~ ")";
        return integral ~ "/(" ~ times(Rational(2)*(b-a),text("sqrt(",times(Rational(2)*v,"π"),")")) ~ ")";
    }

    string project(string axis, bool cdf) {
        auto z = shift.zero ? axis : shift<Rational(0) ? text("(",axis,"+",-shift,")") :
                                                          text("(",axis,"-",shift,")");
        auto density = mixed ? uniformDensity(z) : gaussianDensity(z);
        auto guard = text("if ",axis,"≠",shift," then ");
        if (cdf) {
            // Integration by parts in u gives the boundary probabilities
            // plus z times the product density. The centered law is symmetric.
            assert(mixed);
            string endpoint(Rational u) {
                auto magnitude = u<Rational(0) ? -u : u;
                auto width = Rational(2)*v*u*u;
                auto argument = width.one ? z : text(z,"/sqrt(",width,")");
                return times(magnitude,"erf(" ~ argument ~ ")");
            }
            auto term = endpoint(b);
            if (!a.zero) term = "(" ~ term ~ (a<Rational(0) ? "+" : "-") ~ endpoint(a) ~ ")";
            return guard ~ "1/2+" ~ times((Rational(2)*(b-a)).inverse,term) ~
                "+" ~ z ~ "·" ~ density ~ " else 1/2";
        }
        // Choose zero at an integrable singularity. If the uniform scale
        // stays away from zero the density there has a finite log limit.
        auto limit = a>Rational(0) ? text("log(",b/a,")/(",times(b-a,
            text("sqrt(",times(Rational(2)*v,"π"),")")),")") : "0";
        return "(" ~ guard ~ density ~ " else " ~ limit ~ ")·λ[" ~ axis ~ "]";
    }
}
