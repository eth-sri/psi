// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymstatistics;

public import qsym.collected : observedAtoms;
import qsym.collected : Observation = FiniteStatistics, measure = finiteStatistics;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational;

// PSI chooses how to report rejected observations and assertion failures.
// qsym computes the exact masses and first moment of the terminal law.
struct FiniteStatistics {
    Observation raw;
    alias raw this;

    Rational error(bool normalize, bool noCheck) {
        if (!normalize || noCheck) return raw.failure;
        return raw.total.zero ? Rational(1) : raw.failureShare;
    }

    Rational expectation(bool normalize) {
        if (normalize) return raw.success.zero ? Rational(0) : raw.conditionalMean;
        // Without normalization rejected observations retain their lost mass.
        auto by = Rational(1) - raw.failure;
        return by.zero ? Rational(0) : raw.moment / by;
    }
}

bool finiteStatistics(Arena arena, FunctionResult law, bool tagged, out FiniteStatistics stats) {
    return measure(arena,law,tagged,stats.raw);
}
