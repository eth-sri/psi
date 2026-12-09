// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymoutcomes;

class NeedOutcomes : Exception {
    this() { super("PSI program observes or produces an error outcome"); }
}

// In checked code a result is a distribution of markers. A Dirac marker
// contains a successful return value. The zero marker denotes an assertion
// error. Rejected observations and nontermination have zero *outer* mass.
mixin template QOutcomes() {
    string kernelType(string valueType) {
        auto raw = "Distribution(" ~ valueType ~ ")";
        return tagged ? "Distribution(" ~ raw ~ ")" : raw;
    }

    string successDistributionType(string elementType) {
        return kernelType(elementType);
    }

    // Values explicitly returned by this translation. Strict application
    // preserves a missing payload even if the continuation ignores it.
    private string[string] pointPayload;

    string point(string v) {
        auto marker = "δ(" ~ v ~ ")";
        auto source = tagged ? "δ(" ~ marker ~ ")" : marker;
        pointPayload[source] = v;
        return source;
    }

    string reject(string valueType) {
        return "zeroD(" ~ (tagged ? "Distribution(" ~ valueType ~ ")" : valueType) ~ ")";
    }

    string fault(string valueType) {
        if (!tagged) throw new NeedOutcomes;
        return "δ(zeroD(" ~ valueType ~ "))";
    }

    string liftRaw(string rawDistribution, string valueType) {
        if (!tagged) return rawDistribution;
        auto v = fresh();
        return "bindD(" ~ rawDistribution ~ ",λ(" ~ v ~ ":" ~ valueType ~ ")." ~ point(v) ~ ")";
    }

    string sequence(string source, string inputType, string outputType, string delegate(string) k, string v = null) {
        if (!v) v = fresh();
        auto continuation = "λ(" ~ v ~ ":" ~ inputType ~ ")." ~ k(v);
        if (auto payload = source in pointPayload)
            return "(" ~ continuation ~ ")(" ~ *payload ~ ")";
        if (!tagged) return "bindD(" ~ source ~ "," ~ continuation ~ ")";
        auto m = fresh();
        return "bindD(" ~ source ~ ",λ(" ~ m ~ ":Distribution(" ~ inputType ~ ")).(if massD(" ~ m
             ~ ")=0 then " ~ fault(outputType) ~ " else bindD(" ~ m ~ "," ~ continuation ~ ")))";
    }

    string successPart(string d, string elementType) {
        if (!tagged) return d;
        auto m = fresh();
        return "bindD(" ~ d ~ ",λ(" ~ m ~ ":Distribution(" ~ elementType ~ "))." ~ m ~ ")";
    }

    string errorMass(string d, string elementType) {
        if (!tagged) throw new NeedOutcomes;
        auto m = fresh();
        return "massD(weightD(λ(" ~ m ~ ":Distribution(" ~ elementType ~ ")).[massD(" ~ m ~ ")=0]," ~ d ~ "))";
    }
}
