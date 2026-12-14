// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymsimulate;

import ast.declaration : FunctionDef;
import ast.type : NumericType, isNumericTy;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, BigInt, Rational;
import qsym.sampling : Outcome, Samples;
import std.algorithm : sort;
import std.array : join;
import std.exception : enforce;
import std.stdio : writeln;

private Rational fraction(ulong n, ulong d = 1) {
    return Rational(BigInt(n), BigInt(d));
}

private string display(string[] values, bool tuple) {
    return tuple ? "(" ~ values.join(",") ~ (values.length == 1 ? ",)" : ")") : values[0];
}

private string threshold(string[] names, string[] values) {
    enforce(names.length == values.length, "missing CDF coordinate name");
    string[] factors;
    foreach (i, x; values) {
        auto offset = x == "0" ? "" : x[0] == '-' ? x : "+" ~ x;
        factors ~= "[-" ~ names[i] ~ offset ~ "≤0]";
    }
    return factors.length ? factors.join("·") : "1";
}

private void printCDF(string[] names, ulong[string] histogram, ulong count, ulong errors,
                      bool raw, bool rawError) {
    auto error = fraction(errors, count);
    if (rawError) {
        writeln(error);
        return;
    }
    string[] terms;
    foreach (key; histogram.keys.sort) {
        auto weight = fraction(histogram[key], count);
        terms ~= weight.one ? key : key == "1" ? weight.toString : weight.toString ~ "·" ~ key;
    }
    writeln(raw ? "" : "p[" ~ names.join(",") ~ "] = ", terms.length ? terms.join("+") : "0");
    if (!raw && errors) writeln("Pr[error] = ", error);
}

void simulate(FunctionDef entry, ulong count, bool expectation, bool cdf, bool raw, bool rawError,
              Arena arena, FunctionResult result, bool tagged) {
    enforce(!entry.params.length, "simulation requires a nullary entry function");
    auto tuple = entry.ret.isTupleTy;
    size_t arity = tuple ? tuple.length : 1;
    foreach (i; 0 .. arity) {
        auto ty = isNumericTy(tuple ? tuple[i] : entry.ret);
        enforce(ty && ty <= NumericType.ℝ, "simulation requires real scalars or flat numeric tuples");
    }

    auto samples = new Samples(arena, result, tagged, arity, count, expectation || cdf || rawError);
    if (samples.empty) {
        foreach (_; 0 .. (expectation || cdf || rawError ? 1UL : count)) writeln("⊥");
        return;
    }

    string[] render(Outcome sample) {
        import std.format : format;
        string[] values;
        foreach (q; sample.values) values ~= q.toString;
        foreach (j, x; sample.numeric) {
            auto t = isNumericTy(tuple ? tuple[j] : entry.ret);
            values ~= !expectation && t <= NumericType.ℤt ? format("%.0f", x) : format("%.16e", x);
        }
        return values;
    }

    if (expectation) {
        auto mean = samples.mean();
        writeln(mean.error ? "⊥" : display(render(mean), tuple !is null));
        return;
    }
    ulong[string] histogram;
    ulong errors;
    Outcome sample;
    while (samples.next(sample)) {
        if (!cdf && !rawError) writeln(sample.error ? "⊥" : display(render(sample), tuple !is null));
        else if (sample.error) errors += sample.frequency;
        else if (!rawError) histogram[threshold(entry.retNames, render(sample))] += sample.frequency;
    }
    if (cdf || rawError) printCDF(entry.retNames, histogram, count, errors, raw, rawError);
}
