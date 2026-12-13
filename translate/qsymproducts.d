// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymproducts;

import qsym.number : Rational;
import std.array : join;
import std.conv : text;

// An upper cut U < c on one independent source U ~ Uniform(0,1)
// contributes mass c and replaces that source by c U. Intersect cuts
// on the same source before multiplying. A product already formed from
// U still contains its bit, even if the observation follows the update.
struct UniformCuts {
    private Rational[uint] caps;

    bool observe(uint source, Rational cut, bool below) {
        import core.bitop : popcnt;
        if (popcnt(source)!=1 || cut.words>32) return false;
        // A truncated interval not touching zero would introduce a shift.
        if (!below && cut>Rational(0) && cut<Rational(1)) return false;
        if (below ? cut<=Rational(0) : cut>=Rational(1)) cut = Rational(0);
        else if (!below || cut>=Rational(1)) cut = Rational(1);
        auto previous = source in caps;
        if (!previous || cut<*previous) caps[source] = cut;
        return true;
    }

    bool observed() { return caps.length!=0; }

    Rational fraction(uint sources=uint.max) {
        auto scale = Rational(1);
        foreach (bit,cap; caps) if (sources & bit) scale = scale*cap;
        return scale;
    }
}

// For the product P of n independent unit uniforms, -log(P) is
// Gamma(n,1). Its survival function at -log(t) gives Pr[P <= t].
string productCDF(uint count, string t, string negativeLog) {
    auto cdf = t;
    auto coefficient = Rational(1);
    foreach (j; 1 .. count) {
        coefficient = coefficient / Rational(j);
        cdf ~= text("+(",coefficient,")*",t,"*",negativeLog,"^",j);
    }
    return cdf;
}

struct UniformProduct {
    Rational scale;
    uint count;

    string density(string x) {
        auto u = text("(",x,"/(",scale,"))");
        auto denominator = scale<Rational(0) ? -scale : scale;
        foreach (i; 1..count) denominator = denominator*Rational(i);
        auto weight = count==1 ? "1" : text("(-log(",u,"))^",count-1);
        return text("(if 0<",u,"∧",u,"≤1 then ",weight,"/(",denominator,") else 0)");
    }

    string kernel() {
        return "weightD(λ(t:ℝ)." ~ density("t") ~ ",lebesgueD())";
    }

    string cdf(string x) {
        auto u = text("(",x,"/(",scale,"))");
        auto interior = productCDF(count,u,"(-log(" ~ u ~ "))");
        auto f = text("(if 0<",u," then (if ",u,"<1 then ",interior," else 1) else 0)");
        return scale<Rational(0) ? "(1-" ~ f ~ ")" : f;
    }

    Rational mean() {
        auto m = scale;
        foreach (_; 0..count) m = m/Rational(2);
        return m;
    }
}

// Independent coordinates may be combined only after the caller proves
// their sets of source draws disjoint. The PSI kernel always carries the
// evidence. The terminal query can cancel this known positive constant.
struct UniformProductLaw {
    UniformProduct[] outputs;
    Rational evidence;

    string kernel() {
        if (outputs.length==1) return scaled(outputs[0].kernel);
        string[] names;
        foreach (i; 0..outputs.length) names ~= text("product",i);
        auto result = "δ((" ~ names.join(",") ~ "))";
        foreach_reverse (i,name; names)
            result = "bindD(" ~ outputs[i].kernel ~ ",λ(" ~ name ~ ":ℝ)." ~ result ~ ")";
        return scaled(result);
    }

    string scaled(string value) {
        return evidence.one ? value : text("scaleD((",evidence,"),",value,")");
    }

    string distribution(string[] coordinates, bool normalize, bool cdf) {
        string[] parts;
        if (!normalize && !evidence.one) parts ~= text("(",evidence,")");
        foreach (i,x; coordinates) parts ~= cdf ? outputs[i].cdf(x) : outputs[i].density(x);
        return parts.join("*");
    }
}
