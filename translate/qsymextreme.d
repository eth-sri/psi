// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymextreme;

import qsym.number : Rational;
import qsymcontinuous : ContinuousLaw;
import samplefrom : Token;
import std.array : join;
import std.conv : text;

// The maximum has CDF ∏ Fᵢ, the minimum has survival function ∏ (1-Fᵢ).
// Differentiate the product, grouping identical laws to keep repeated
// draws compact. The source bits distinguish independent draws from aliases.
struct Extreme {
    private struct Group {
        Token kind;
        Rational a, b;
        uint count = 1;
    }
    private Group[] groups;
    private uint sources;
    bool minimum;

    bool active() { return groups.length != 0; }

    static Extreme draw(bool minimum, uint source, Token kind, Rational a, Rational b) {
        return Extreme([Group(kind,a,b)],source,minimum);
    }

    // A constant outside a known support cannot win the comparison.
    bool neutral(Rational c) {
        foreach (g; groups) if (g.kind == Token.uniform && (minimum ? c >= g.b : c <= g.a))
            return true;
        return false;
    }

    bool merge(Extreme b) {
        if (minimum != b.minimum || (sources & b.sources)) return false;
        sources |= b.sources;
        groups = groups.dup;
        foreach (part; b.groups) {
            size_t i;
            while (i < groups.length && (groups[i].kind != part.kind ||
                groups[i].a != part.a || groups[i].b != part.b)) ++i;
            if (i < groups.length) groups[i].count += part.count;
            else {
                if (groups.length >= 8) return false; // quadratic product rule
                groups ~= part;
            }
        }
        return true;
    }

    string mean() {
        auto g = groups[0];
        auto sign = minimum ? "-" : "+";
        if (groups.length == 1) {
            if (g.kind == Token.uniform) {
                auto gap = (g.b-g.a)/Rational(g.count+1);
                return (minimum ? g.a+gap : g.b-gap).toString;
            }
            // For standard normals, integrate n x φ Φ^(n-1) by parts:
            // n(n-1) ∫ φ² Φ^(n-2). For n=2 the integral is 1/(2√π);
            // for n=3 symmetry halves it. Reflect to get the minimum.
            if (g.count == 2 || g.count == 3)
                return text("(",g.a,")",sign,"(",g.count,"/2)*sqrt((",g.b,")/π)");
        } else if (groups.length == 2) {
            auto h = groups[1];
            if (g.count != 1 || h.count != 1 || g.kind != Token.gauss || h.kind != Token.gauss)
                return null;
            // max/min = (X+Y ± |X-Y|)/2. X-Y is itself Gaussian.
            auto d = g.a-h.a, v = g.b+h.b, two = Rational(2);
            return text("(",(g.a+h.a)/two,")",sign,"((",d/two,")*erf((",d,")/sqrt((",
                        two*v,")))+sqrt((",v/two,")/π)*exp((",-(d*d)/(two*v),")))");
        }
        return null;
    }

    string distribution() {
        string[] weights, factors;
        foreach (g; groups) {
            auto a = text("(",g.a,")"), b = text("(",g.b,")");
            auto law = ContinuousLaw(g.kind,a,b);
            auto weight = law.weight("t");
            string factor;
            if (g.kind == Token.uniform) {
                weight = "[" ~ law.support("t") ~ "]*" ~ weight;
                factor = text("(",minimum ? b ~ "-t" : "t-" ~ a, ")/(",g.b-g.a,")");
                // The same group's density already enforces this interval.
                // Other groups need the constant tails of its CDF as well.
                if (groups.length > 1)
                    factor = text("if t<",a," then ",minimum ? 1 : 0,
                                  " else if ",b,"<t then ",minimum ? 0 : 1," else ",factor);
            } else {
                factor = text("(1",minimum ? "-" : "+","erf((t-",a,")/sqrt((",
                              Rational(2)*g.b,"))))/2");
            }
            weights ~= text(g.count,"*",weight);
            factors ~= "(" ~ factor ~ ")";
        }
        string[] terms;
        foreach (i, w; weights) {
            foreach (j, g; groups) {
                auto exponent = g.count - (i == j);
                if (exponent) w ~= text("*",factors[j],"^",exponent);
            }
            terms ~= w;
        }
        return "weightD(λ(t:ℝ)." ~ terms.join("+") ~ ",lebesgueD())";
    }
}
