// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymcontinuous;

import samplefrom : Token;

// A real sampler's continuous part has an explicit support and smooth
// weight. The unconditioned sampler may also specialize to a Dirac.
struct ContinuousLaw {
    Token kind;
    string a, b;

    string support(string x) const {
        if (kind == Token.uniform) return a ~ "≤" ~ x ~ "∧" ~ x ~ "≤" ~ b;
        if (kind == Token.exponential) return "0≤" ~ x;
        return "true";
    }

    string weight(string x) const {
        switch (kind) {
            case Token.uniform: return "(1/(" ~ b ~ "-" ~ a ~ "))";
            case Token.gauss: return "(exp(-(" ~ x ~ "-" ~ a ~ ")^2/(2*" ~ b ~ "))/sqrt(2*π*" ~ b ~ "))";
            case Token.laplace: return "(exp(-abs(" ~ x ~ "-" ~ a ~ ")/" ~ b ~ ")/(2*" ~ b ~ "))";
            case Token.exponential: return "(" ~ a ~ "*exp(-" ~ x ~ "*" ~ a ~ "))";
            default: assert(false);
        }
    }

    string distribution(string x) const {
        auto active = support(x);
        auto density = weight(x);
        if (active != "true") density = "[" ~ active ~ "]*" ~ density;
        auto ac = "weightD(λ(" ~ x ~ ":ℝ)." ~ density ~ ",lebesgueD())";
        if (kind == Token.exponential) return ac;
        auto singular = kind == Token.uniform ? a ~ "=" ~ b : b ~ "=0";
        return "(if " ~ singular ~ " then δ((" ~ a ~ ":ℝ)) else " ~ ac ~ ")";
    }
}
