// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymsimulate;

import ast.declaration : FunctionDef;
import ast.type : NumericType, isNumericTy;
import qsym.binding : BoundOp, BoundTerm;
import qsym.finite : observedSupport, WeightedAtom;
import qsym.functional : FunctionSyntax;
import qsym.ir : BigInt, Builtin, Op, Rational, Session;
import qsym.simplify : Options, DensityMode;
import qsymtranslate : Translator;
import std.algorithm : sort;
import std.array : join;
import std.exception : enforce;
import std.random : uniform;
import std.stdio : writeln;

private Rational fraction(ulong n, ulong d = 1) {
    return Rational(BigInt(n), BigInt(d));
}

private struct Outcome {
    Rational[] values;
    bool error;
}

// Keep the cut points exact, even when a probability is much smaller than
// machine epsilon. Refine the random binary fraction only at ambiguous cuts.
private struct Cut {
    uint prefix;
    Rational probability;

    this(Rational p) {
        probability = p;
        prefix = cast(uint)((p.numerator << 32) / p.denominator).toLong();
    }

    bool above(uint bits, ref BigInt lower, ref BigInt scale) {
        if (prefix != bits) return prefix > bits;
        if (!scale) {
            lower = BigInt(bits);
            scale = BigInt(1) << 32;
        }
        while (true) {
            auto scaled = probability.numerator * scale;
            auto left = probability.denominator * lower;
            if (left >= scaled) return false;
            if (left + probability.denominator <= scaled) return true;
            lower = (lower << 32) + uniform!("[)")(0UL, 1UL << 32);
            scale <<= 32;
        }
    }
}

private struct FiniteLaw {
    Outcome[] atoms;
    Cut[] cuts;

    size_t draw() {
        if (!cuts.length) return 0;
        size_t lo = 0, hi = cuts.length;
        auto bits = cast(uint)uniform!("[)")(0UL, 1UL << 32);
        BigInt lower, scale;
        while (lo < hi) {
            auto mid = lo + (hi - lo) / 2;
            if (cuts[mid].above(bits, lower, scale)) hi = mid;
            else lo = mid + 1;
        }
        return lo;
    }
}

// The closed qsym kernel has already accounted for observations, assertions
// and termination. Normalize its outer mass, keeping errors in the population.
private bool finiteLaw(FunctionDef entry, out FiniteLaw law) {
    auto compiler = new Translator;
    compiler.preferPushforward = true;
    auto term = compiler.translate(entry);
    enforce(!compiler.realParameters.length, "simulation requires concrete parameters");
    auto session = Session.open();
    auto arena = session.arena;
    FunctionSyntax syntax;
    auto result = syntax.run(arena, term, [], Options(DensityMode.preserve, false));
    enforce(!syntax.scalar.variables.length && !syntax.functions.length,
            "simulation requires a closed program");
    auto b = result.bindings;
    WeightedAtom[] support;
    if (result.scalarOnly || result.exhausted ||
        !observedSupport(arena, b, result.reduction.output, support)) return false;

    Rational scalar(BoundTerm value) {
        auto node = b.node(value);
        enforce(node.op == BoundOp.scalar, "simulation requires scalar components");
        auto t = arena.at(node.data);
        auto v = arena.view(t);
        if (v.op == Op.boolLit) return Rational(v.value);
        while (v.op == Op.builtin && v.value >= Builtin.castNZ && v.value <= Builtin.castRC) {
            t = arena.viewChild(t, 0);
            v = arena.view(t);
        }
        enforce(arena.isNumber(t) && arena.number(t).im.zero, "simulation requires real values");
        return arena.number(t).re;
    }

    Rational[] cumulative;
    Rational total;
    foreach (atom; support) {
        enforce(atom.weight >= Rational(0), "simulation encountered a negative mass");
        total = total + atom.weight;
        cumulative ~= total;
        auto value = b.at(b.node(atom.dirac).a);
        if (compiler.hasOutcomeMarkers) {
            if (b.node(value).op == BoundOp.distributionZero) {
                law.atoms ~= Outcome(null, true);
                continue;
            }
            enforce(b.node(value).op == BoundOp.distributionDirac, "invalid simulation outcome");
            value = b.at(b.node(value).a);
        }
        Outcome sample;
        if (entry.ret.isTupleTy) {
            auto n = b.node(value);
            while (n.op == BoundOp.pair || n.op == BoundOp.vectorCons) {
                sample.values ~= scalar(b.at(n.a));
                n = b.node(b.at(n.b));
            }
            enforce(n.op == BoundOp.unit || n.op == BoundOp.vectorNil, "invalid sample tuple");
        } else sample.values ~= scalar(value);
        enforce(sample.values.length == entry.numReturns, "wrong sample arity");
        law.atoms ~= sample;
    }
    foreach (i, end; cumulative)
        if (i + 1 < cumulative.length) law.cuts ~= Cut(end / total);
    return true;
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

void simulate(FunctionDef entry, ulong count, bool expectation, bool cdf, bool raw, bool rawError) {
    enforce(count > 0, "simulation count must be positive");
    enforce(!entry.params.length, "simulation requires a nullary entry function");
    auto tuple = entry.ret.isTupleTy;
    size_t arity = tuple ? tuple.length : 1;
    foreach (i; 0 .. arity) {
        auto ty = isNumericTy(tuple ? tuple[i] : entry.ret);
        enforce(ty && ty <= NumericType.ℝ, "simulation requires real scalars or flat numeric tuples");
    }

    FiniteLaw law;
    if (!finiteLaw(entry, law))
        return sampleDirect(entry, count, expectation, cdf, raw, rawError);
    if (!law.atoms.length) {
        // No run survives conditioning.
        foreach (_; 0 .. (expectation || cdf ? 1UL : count)) writeln("⊥");
        return;
    }
    auto frequencies = new ulong[](law.atoms.length);
    string[] labels;
    if (!expectation && !cdf) {
        foreach (atom; law.atoms) {
            string[] values;
            foreach (v; atom.values) values ~= v.toString;
            labels ~= atom.error ? "⊥" : display(values, tuple !is null);
        }
    }
    foreach (_; 0 .. count) {
        auto index = law.draw();
        if (expectation || cdf) ++frequencies[index];
        else writeln(labels[index]);
    }
    if (!expectation && !cdf) return;

    auto sums = new Rational[](arity);
    ulong[string] histogram;
    ulong errors;
    foreach (i, n; frequencies) {
        if (!n) continue;
        auto atom = law.atoms[i];
        if (atom.error) {
            errors += n;
        } else if (expectation) {
            foreach (j, value; atom.values) sums[j] = sums[j] + fraction(n) * value;
        } else {
            string[] values;
            foreach (v; atom.values) values ~= v.toString;
            histogram[threshold(entry.retNames, values)] += n;
        }
    }
    if (expectation) {
        string[] values;
        if (errors < count) foreach (sum; sums) values ~= (sum / fraction(count - errors)).toString;
        writeln(errors == count ? "⊥" : display(values, tuple !is null));
    } else printCDF(entry.retNames, histogram, count, errors, raw, rawError);
}

// A fallback for straight-line numeric programs whose kernels still
// contain integrals or sums. Compile the checked AST once. Each instruction
// evaluates its source expression once per run, even for a shared draw.
// Only resolved prelude calls select a primitive. Unsupported statements
// (especially observations) must never be skipped.
private struct NativeSampler {
    import ast.declaration : Declaration;
    import ast.expression;
    import ast.semantic_ : isPreludeCall;
    import std.math : ceil, floor, isFinite, isNaN, log, sqrt;
    import std.mathspecial : normalDistributionInverse;

    alias Operation = real function(real, real);
    struct Step {
        Operation op;
        size_t a, b, result;
    }
    real[] slots;
    size_t[Declaration] local;
    Step[] steps;
    size_t[] results;
    bool returned, continuous, integerDraw;
    bool integral = true;
    // On all supported platforms real can represent integers in this open
    // interval exactly. Reject rounded boundary values as well as overflows.
    static bool exactInteger(real x) { return -0x1p53L < x && x < 0x1p53L; }
    enum invalid = size_t.max;

    static real openUnit() { return uniform!"()"(0.0L, 1.0L); }

    Operation primitive(CallExp call, size_t arity) {
        auto name = isPreludeCall(call);
        if (arity == 1 && (name == "flip" || name == "bernoulli")) {
            integral = false;
            return (p, _) => p < 0 || p > 1 ? real.nan : openUnit() < p;
        }
        if (arity == 2 && name == "uniformInt") {
            integerDraw = true;
            return (x, y) {
                auto a = ceil(x), b = floor(y);
                if (a > b) return real.nan;
                enforce(exactInteger(a) && exactInteger(b), "integer sampling range exceeds exact precision");
                return cast(real)uniform!"[]"(cast(long)a, cast(long)b);
            };
        }
        continuous = true;
        if (arity == 1) switch (name) {
            case "rayleigh": return (x, _) => x < 0 ? real.nan : sqrt(-2*x*log(openUnit()));
            case "exponential": return (x, _) => x <= 0 ? real.nan : -log(openUnit())/x;
            default: return null;
        }
        if (arity != 2) return null;
        switch (name) {
            case "uniform": return (x, y) => x > y ? real.nan : x + (y-x)*openUnit();
            case "gauss": return (x, y) => y < 0 ? real.nan : x + sqrt(y)*normalDistributionInverse(openUnit());
            case "laplace": return (x, y) => y < 0 ? real.nan :
                x + (uniform(0,2) ? y : -y)*log(openUnit());
            case "pareto": return (x, y) => x <= 0 || y <= 0 ? real.nan : y / openUnit()^^(1/x);
            default: return null;
        }
    }

    size_t emit(Operation op, size_t a, size_t b = 0) {
        if (!op || a == invalid || b == invalid) return invalid;
        steps ~= Step(op, a, b, slots.length);
        slots ~= real.nan;
        return slots.length - 1;
    }

    static Expression operand(Expression e) {
        while (auto let = cast(LetExp)e) {
            if (auto source = let.isForward(true)) e = source;
            else {
                if (let.s.blscope_) break;
                foreach (s; let.s.s) {
                    auto discard = cast(ForgetExp)s;
                    if (!discard || discard.val) return e;
                }
                e = let.e;
            }
        }
        return e;
    }

    size_t compile(Expression e) {
        e = operand(e);
        auto type = isNumericTy(e.type);
        if (!type || type > NumericType.ℝ) return invalid;
        if (auto ann = cast(TypeAnnotationExp)e)
            return type >= isNumericTy(ann.e.type) ? compile(ann.e) : invalid;
        if (auto id = cast(Identifier)e) {
            for (auto d = id.meaning; d; d = d.splitFrom)
                if (auto slot = d in local) return *slot;
            return invalid;
        }
        if (auto lit = cast(LiteralExp)e) {
            auto q = lit.asRationalConstant();
            if (!q) return invalid;
            auto parts = q.get();
            auto value = cast(real)parts[0] / cast(real)parts[1] * (cast(real)parts[2])^^parts[3];
            if (!isFinite(value) || (!value && parts[0] != 0)) return invalid;
            if (!lit.asIntegerConstant()) integral = false;
            slots ~= value;
            return slots.length - 1;
        }
        if (auto c = cast(CallExp)e) {
            auto tuple = cast(TupleExp)operand(c.arg);
            auto args = tuple ? tuple.e : [c.arg];
            auto op = primitive(c, args.length);
            if (!op) return invalid;
            auto a = compile(args[0]);
            return emit(op, a, args.length == 2 ? compile(args[1]) : 0);
        }
        if (auto u = cast(UMinusExp)e) return emit((x, _) => -x, compile(u.e));
        if (auto b = cast(ABinaryExp)e) {
            auto x = compile(b.e1);
            auto y = compile(b.e2);
            if (cast(AddExp)b) return emit((x,y) => x+y, x,y);
            if (cast(SubExp)b) return emit((x,y) => x-y, x,y);
            if (cast(MulExp)b) return emit((x,y) => x*y, x,y);
            if (cast(DivExp)b) {
                integral = false;
                return emit((x,y) => !y ? real.nan : x/y, x,y);
            }
            if (cast(LtExp)b) return emit((x,y) => x<y, x,y);
            if (cast(LeExp)b) return emit((x,y) => x<=y, x,y);
            if (cast(GtExp)b) return emit((x,y) => x>y, x,y);
            if (cast(GeExp)b) return emit((x,y) => x>=y, x,y);
        }
        return invalid;
    }

    bool statement(Expression e) {
        if (auto d = cast(ForgetExp)e) return !d.val;
        if (returned) return false;
        if (auto block = cast(CompoundExp)e) {
            foreach (s; block.s) if (!statement(s)) return false;
            return true;
        }
        if (auto check = cast(AssertExp)e) {
            import astopt : noCheck;
            return noCheck || emit((x, _) => x ? x : real.nan, compile(check.e)) != invalid;
        }
        if (auto d = cast(DefineExp)e) {
            auto id = cast(Identifier)d.e1;
            if (!id || !id.meaning || d.replacements.length) return false;
            auto value = compile(d.e2);
            if (value == invalid) return false;
            local[id.meaning] = value;
            return true;
        }
        if (auto ret = cast(ReturnExp)e) {
            auto value = operand(ret.e);
            auto tuple = cast(TupleExp)value;
            foreach (part; tuple ? tuple.e : [value]) {
                auto slot = compile(part);
                if (slot == invalid) return false;
                results ~= slot;
            }
            returned = true;
            return true;
        }
        return false;
    }

    bool draw() {
        foreach (s; steps) {
            auto value = s.op(slots[s.a], slots[s.b]);
            if (isNaN(value)) return false; // checked domain error
            enforce(isFinite(value), "numeric overflow while sampling");
            if (!continuous) enforce(exactInteger(value), "integer sampling arithmetic exceeds exact precision");
            slots[s.result] = value;
        }
        return true;
    }
}

private void sampleDirect(FunctionDef entry, ulong count, bool expectation, bool cdf,
                          bool raw, bool rawError) {
    import std.format : format;
    import std.conv : to;
    import std.math : isNaN;
    NativeSampler sampler;
    enforce(sampler.statement(entry.body_) && sampler.returned &&
            (sampler.continuous || (sampler.integerDraw && sampler.integral)) &&
            sampler.results.length == entry.numReturns,
            "simulation needs concrete finite support or a supported straight-line numeric program");
    if (!sampler.continuous) foreach (x; sampler.slots)
        if (!x.isNaN) enforce(NativeSampler.exactInteger(x), "integer sampling literal exceeds exact precision");
    auto tuple = entry.ret.isTupleTy;
    auto totals = new BigInt[](sampler.results.length);
    auto means = new real[](sampler.results.length);
    means[] = 0;
    ulong errors;
    ulong[string] histogram;
    foreach (i; 0 .. count) {
        if (!sampler.draw()) {
            ++errors;
            if (!expectation && !cdf) writeln("⊥");
            continue;
        }
        string[] values;
        foreach (j, index; sampler.results) {
            auto x = sampler.slots[index];
            if (!sampler.continuous) {
                auto n = cast(long)x;
                if (expectation) totals[j] += n;
                else if (!(cdf && rawError)) values ~= to!string(n);
            } else if (expectation) means[j] += (x-means[j])/(i+1-errors);
            else if (!(cdf && rawError)) {
                auto t = isNumericTy(tuple ? tuple[j] : entry.ret);
                values ~= t <= NumericType.ℤt ? format("%.0f", x) : format("%.16e", x);
            }
        }
        if (cdf) {
            if (!rawError) ++histogram[threshold(entry.retNames, values)];
        } else if (!expectation) writeln(display(values, tuple !is null));
    }
    if (expectation) {
        string[] values;
        if (count == errors) {
            writeln("⊥");
            return;
        }
        if (sampler.continuous) foreach (mean; means) values ~= format("%.16e", mean);
        else foreach (total; totals) values ~= Rational(total, BigInt(count-errors)).toString;
        writeln(display(values, tuple !is null));
    } else if (cdf) printCDF(entry.retNames, histogram, count, errors, raw, rawError);
}
