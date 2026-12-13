// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymknots;

import qsym.number : Rational;
import std.array : join;
import std.conv : text;

// The convolution of n translated uniforms is the nth finite difference of
// a truncated power, divided by the volume of the box. The same knots work
// for a smoothed density and its CDF, using successive Gaussian primitives.
struct BoxKnots {
    struct Knot { Rational position, coefficient; uint derivative; }
    Knot[] terms;
    Rational high, volume;
    size_t order;

    bool build(Rational low, Rational[] widths) {
        high = low;
        volume = Rational(1);
        terms = [Knot(low,Rational(1))];
        foreach (width; widths) {
            volume = volume * width;
            if (!convolve(Rational(0),width,0,Rational(1))) return false;
        }
        return true;
    }

    // Store coefficients of (t-k)_+^j / j!. Convolution adds the two
    // degrees plus one. For c x^p on [a,b] the two endpoint expansions
    // have coefficients +f^(j)(a), -f^(j)(b). Degree zero recovers the
    // usual difference for an unweighted uniform.
    bool convolve(Rational lower, Rational upper, uint power, Rational c) {
        high = high + upper;
        ++order;
        auto previous = terms;
        terms = null;
        foreach (i, endpoint; [lower,upper]) {
            auto factor = i ? -c : c;
            foreach (j; 0..power+1) {
                auto coefficient = factor;
                foreach (_; j..power) coefficient = coefficient * endpoint;
                factor = factor * Rational(power-j);
                if (coefficient.zero) continue;
                foreach (k; previous) if (!k.coefficient.zero) {
                    auto pos = k.position+endpoint;
                    auto derivative = k.derivative+j;
                    size_t index;
                    while (index < terms.length && (terms[index].position != pos ||
                           terms[index].derivative != derivative)) ++index;
                    if (index == terms.length) {
                        if (terms.length == 32) return false;
                        terms ~= Knot(pos,Rational(0),derivative);
                    }
                    auto v = terms[index].coefficient+k.coefficient*coefficient;
                    if (v.words > 128) return false;
                    terms[index].coefficient = v;
                }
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
        foreach (k; terms) if (!k.coefficient.zero) {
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


// Factor the monomial out of a guarded qsym weight, preserving all
// comparisons for integralBounds. Reject signed weights and partial terms.
struct PowerCell {
    Rational lower, upper, coefficient, mass;
    uint degree;

    import qsym.ir : Arena, Term;
    bool read(Arena a, Term weight, Term x) {
        import qsym.ir : Op;
        import qsym.integration : IntegralBounds, integralBounds;
        uint budget = 64;
        Term strip(Term t) {
            if (!budget) return Term.init;
            --budget;
            auto n = a.view(t);
            if (t == x || (n.op == Op.pow && a.viewChild(t,0) == x)) {
                if (t != x && n.value > 6) return Term.init;
                degree += t == x ? 1 : cast(uint)n.value;
                return a.real_(1);
            }
            if (n.op != Op.mask && n.op != Op.mul) return t;
            auto left = a.viewChild(t,0);
            if (n.op == Op.mul) left = strip(left);
            auto right = strip(a.viewChild(t,1));
            if (left == Term.init || right == Term.init) return Term.init;
            return n.op == Op.mask ? a.mask(left,right) : a.mul(left,right,true);
        }
        auto guard = strip(weight);
        IntegralBounds b;
        if (degree > 6 || guard == Term.init || !integralBounds(a,guard,x,b) ||
            b.zero || !b.hasLower || !b.hasUpper || b.lower >= b.upper ||
            b.coefficient < Rational(0) || (degree%2 && b.lower < Rational(0))) return false;
        lower = b.lower;
        upper = b.upper;
        coefficient = b.coefficient;
        auto lo = lower, hi = upper;
        foreach (_; 0..degree) {
            lo = lo*lower;
            hi = hi*upper;
        }
        mass = coefficient*(hi-lo)/Rational(degree+1);
        return mass > Rational(0) && mass.words <= 128;
    }

    bool addTo(ref BoxKnots grid, Rational slope, bool normalize) {
        if (slope.zero) {
            if (!normalize) grid.volume = grid.volume/mass;
            return true;
        }
        auto left = slope*lower, right = slope*upper;
        if (left > right) {
            import std.algorithm : swap;
            swap(left,right);
        }
        auto scale = slope < Rational(0) ? -slope : slope;
        foreach (_; 0..degree) scale = scale*slope;
        if (normalize) scale = scale*mass;
        return grid.convolve(left,right,degree,coefficient/scale);
    }
}
