// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymknots;

import qsym.number : Rational;
import std.array : join;
import std.conv : text;

// The convolution of n translated uniforms is the nth finite difference of
// a truncated power, divided by the volume of the box. The same knots work
// for a smoothed density and its CDF, using successive Gaussian primitives.
struct UniformKnots {
    struct Knot { Rational position; long coefficient; }
    Knot[] terms;
    Rational high, volume;
    size_t order;

    bool build(Rational low, Rational[] widths) {
        order = widths.length;
        high = low;
        volume = Rational(1);
        terms = [Knot(low,1)];
        foreach (width; widths) {
            high = high + width;
            volume = volume * width;
            auto previous = terms.dup;
            foreach (k; previous) {
                auto shifted = k.position + width;
                size_t j;
                while (j < terms.length && terms[j].position != shifted) ++j;
                if (j == terms.length) {
                    if (terms.length == 32) return false;
                    terms ~= Knot(shifted,0);
                }
                terms[j].coefficient -= k.coefficient;
            }
        }
        return true;
    }

    // H_m(z) = E[(z-N)_+^m] for N ~ Normal(0,v), with H_0 the CDF.
    // Integration by parts gives H_1 = z H_0 + v φ_v(z) and
    // H_m = z H_{m-1} + (m-1) v H_{m-2}. Collect coefficients before
    // rendering so each knot costs just one erf and one exponential.
    string normal(Rational v, string x, bool cdf) {
        auto degree = cdf ? order : order-1;
        auto denominator = volume;
        string polynomial(bool density, string z) {
            auto a = [Rational(density ? 0 : 1)];
            auto b = [density ? v : Rational(0), a[0]];
            foreach (i; 2..degree+1) {
                auto c = Rational(0) ~ b;
                foreach (j,t; a) c[j] = c[j] + Rational(i-1)*v*t;
                a = b;
                b = c;
            }
            string[] parts;
            foreach (j,c; degree ? b : a) if (!c.zero)
                parts ~= text("(",c,")",j ? text("*",z,"^",j) : "");
            return parts.join("+");
        }
        foreach (i; 2..degree+1) denominator = denominator * Rational(i);
        string[] differences;
        foreach (k; terms) if (k.coefficient) {
            auto z = text("(",x,"-(",k.position,"))");
            auto twice = Rational(2)*v;
            auto h = text("(",polynomial(false,z),")*erf(",z,"/sqrt((",twice,")))/2");
            if (degree)
                h ~= text("+(",polynomial(true,z),")*exp(-",z,"^2/(",twice,"))/sqrt((",twice,")*π)");
            differences ~= text("(",k.coefficient,")*(",h,")");
        }
        // Dropping the 1/2 in H_0 subtracts half a monic polynomial of
        // degree m. Its nth difference vanishes for the density and leaves
        // precisely 1/2 after scaling for the CDF.
        return text(cdf ? "1/2+" : "","(",differences.join("+"),")/(",denominator,")");
    }
}
