// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymresults;

import ast.declaration : FunctionDef;
import ast.expression : Expression;
import ast.type : NumericType, isNumericTy;
import astopt : noCheck;
import qsym.binding : IntegrationLevel, BoundOp, BoundTerm;
import qsym.finite : WeightedAtom;
import qsymstatistics : FiniteStatistics, finiteStatistics, observedAtoms;
import qsym.functional : FunctionSyntax, FunctionResult, unaryCall;
import qsym.ir : Arena, Number, Op, Rational, Session;
import qsymformats : Formats;
import qsymtranslate : Translator, Env;
import std.array : join;
import std.conv : text;
import std.exception : enforce;

// A PSI query observes the terminal kernel. Successes and assertion errors
// retain separate mass. A rejected observation contributes to neither.
string queryResult(FunctionDef entry, bool expectation, bool cdf, bool raw,
                   bool rawError, bool noNormalize,
                   Formats formats = Formats.init, string path = null,
                   IntegrationLevel integration = IntegrationLevel.full, bool compact = false,
                   bool pmf = false) {
    auto session = Session.open();
    auto arena = session.arena;
    FunctionSyntax syntax;
    syntax.integration = integration;
    auto translator = new Translator;
    translator.preferPushforward = expectation || cdf || rawError;
    auto program = translator.translate(entry);
    auto names = entry.retNames;
    bool normalize = entry.getName == "main" && !noNormalize;
    if (normalize && translator.countedSum.posterior.length) {
        program = translator.countedSum.posterior;
        translator.hasNormalizedDensity = true;
    }
    if (normalize && translator.clippedPosterior.length) {
        program = translator.clippedPosterior;
        translator.hasNormalizedDensity = true;
    }
    // The innovation variances prove the likelihood is strictly positive.
    // Its product still scales the original, unnormalized kernel.
    if (normalize && translator.gaussianPosterior.length) {
        program = translator.gaussianPosterior;
        translator.hasNormalizedDensity = true;
    }

    // Declare the parameters at their PSI types. In particular Bool and
    // integer inputs cannot be silently promoted to open real parameters.
    Env env;
    string[] args, inputs;
    string[string] aliases;
    bool[string] used;
    foreach (p; entry.params) used[p.getName] = true;
    foreach (name; names) used[name] = true;
    string parameter(string name, string ty) {
        auto symbol = text("psiQuery", aliases.length, "Arg");
        while (symbol in used) symbol ~= "X";
        syntax.declare(symbol ~ ":" ~ ty);
        aliases[symbol] = name;
        return symbol;
    }
    foreach (name; translator.realParameters()) {
        while (name in used) name ~= "'";
        used[name] = true;
        program = "(" ~ program ~ ")(" ~ parameter(name, "ℝ") ~ ")";
    }
    foreach (p; entry.params) {
        args ~= p.getName;
        auto value = parameter(p.getName, translator.typeName(p.vtype, env));
        inputs ~= value;
        env[p] = value;
    }
    if (inputs.length) {
        auto actual = entry.isTuple && inputs.length == 1 ? "(" ~ inputs[0] ~ ",)" : Translator.pack(inputs);
        program = "(" ~ program ~ ")(" ~ actual ~ ")";
    }
    auto ty = translator.typeName(entry.ret, env);
    auto successes = translator.successPart(program, ty);
    auto errors = translator.hasOutcomeMarkers ? translator.errorMass(program, ty) : "(0:ℝ)";
    auto total = "massD(" ~ program ~ ")";
    auto mass = "massD(" ~ successes ~ ")";

    bool exhausted;
    scope (success) if (exhausted) {
        import std.stdio : stderr;
        stderr.writeln("simplification budget exhausted; showing the partial result");
    }
    FunctionResult evaluate(string source) {
        auto result = syntax.run(arena,source);
        foreach (v; syntax.scalar.variables)
            enforce(v.name in aliases, "unbound scalar in qsym translation: " ~ v.name);
        foreach (v; syntax.functions)
            enforce(v.name in aliases, "unbound function in qsym translation: " ~ v.name);
        exhausted |= result.exhausted;
        return result;
    }
    FunctionSyntax printer() {
        // Give the printer the actual free names, so its fresh binders
        // cannot capture an input such as x when displaying a density.
        auto display = syntax;
        display.scalar.variables = syntax.scalar.variables.dup;
        display.functions = syntax.functions.dup;
        foreach (ref v; display.scalar.variables) v.name = aliases[v.name];
        foreach (ref v; display.functions) v.name = aliases[v.name];
        return display;
    }
    string show(FunctionResult result, bool primary = true) {
        auto display = printer();
        if (formats.active()) {
            auto fmt = formats;
            if (!primary) fmt.plot = fmt.casBench = false;
            return fmt.render(arena,display,result,path,names.length == 1 ? names[0] : "x");
        }
        return display.format(arena,result);
    }
    bool equals(FunctionResult result, long value) {
        return !result.exhausted && (result.scalarOnly || result.lowered)
            && arena.isNumber(result.scalar.output) && arena.number(result.scalar.output) == Number(value);
    }
    auto given = args.length ? "|" ~ args.join(",") : "";
    string named(string result, string failure = null) {
        if (raw) return result;
        auto text = "p[" ~ names.join(",") ~ given ~ "] = " ~ result;
        if (failure.length) text ~= "\nPr[error" ~ given ~ "] = " ~ failure;
        return text;
    }
    // Observe the original law once. A finite observation already contains
    // both masses, including explicit failures. Running the program again
    // inside separate mass, error and success queries can be much costlier.
    FunctionResult original;
    bool plain = !expectation && !cdf && !rawError && !formats.active();
    // Recognize an arithmetic progression only at a terminal observation.
    // A point inside a nested distribution can itself be observed by PSI.
    auto returnKind = isNumericTy(entry.ret);
    bool numeric = !formats.active() && integration == IntegrationLevel.full &&
        names.length == 1 && returnKind >= NumericType.Bool && returnKind <= NumericType.ℝ;
    bool scalarLaw = numeric && returnKind != NumericType.Bool;
    bool statistics = numeric && (expectation || rawError);
    if (scalarLaw || (!formats.active() && integration == IntegrationLevel.full && names.length == 2)) {
        import qsymgeometric : GeometricMoments;
        GeometricMoments geometric;
        if (translator.geometricMoments(entry,normalize,geometric)) {
            if (rawError) return geometric.failure;
            auto result = geometric.project(names,expectation,cdf,pmf);
            auto failure = geometric.failure == "0" ? null : geometric.failure;
            if (!expectation) return named(result,failure);
            if (raw) return failure == "1" ? "⊥" : result;
            auto condition = failure ? "|¬error" ~ (args.length ? "," ~ args.join(",") : "") : given;
            return "𝔼[" ~ names.join(",") ~ condition ~ "] = " ~ result ~
                (failure ? "\nPr[error] = " ~ failure : "");
        }
    }
    if (scalarLaw) {
        if (translator.normalProduct.active && !pmf) {
            auto product = translator.normalProduct;
            if (rawError) return "0";
            if (expectation)
                return (raw ? "" : "𝔼[" ~ names[0] ~ given ~ "] = ") ~ product.mean.toString;
            if (!cdf || product.mixed) return named(product.project(names[0],cdf));
        }
        import qsymcrossing : UniformCrossing;
        UniformCrossing crossing;
        if (translator.uniformCrossing(entry,crossing)) {
            if (rawError) return "0";
            if (expectation)
                return (raw ? "" : "𝔼[" ~ names[0] ~ given ~ "] = ") ~ crossing.expectation();
            if (pmf) return named(crossing.pmf(names[0]));
            return named(cdf ? crossing.cdf(names[0]) : crossing.measure(names[0]));
        }
    }
    if (scalarLaw && !translator.smoothVariance.zero && !pmf) {
        auto grid = translator.smoothKnots;
        if (rawError) return "0";
        if (expectation) {
            auto mean = (grid.terms[0].position+grid.high)/Rational(2);
            return (raw ? "" : "𝔼[" ~ names[0] ~ given ~ "] = ") ~ mean.toString;
        }
        if (cdf) {
            auto x = parameter(names[0],"ℝ");
            return named(show(syntax.run(arena,grid.normal(translator.smoothVariance,x,true))));
        }
    }
    if (translator.countedSum.posterior.length && integration == IntegrationLevel.full) {
        auto count = translator.countedSum;
        if (rawError) return "0";
        auto scale = normalize ? Rational(1) : count.evidence;
        if (expectation) {
            auto mean = show(syntax.run(arena,text("(",scale*count.mean,":ℝ)")));
            return (raw ? "" : "𝔼[" ~ names[0] ~ given ~ "] = ") ~ mean;
        }
        if (cdf) {
            auto value = translator.countedCDF(parameter(names[0],"ℝ"));
            return named(show(syntax.run(arena,text("(",scale,")*",value))));
        }
    }
    // Each product here has a continuous law with a known
    // positive normalization. Integrate its independent factors separately
    // instead of integrating the full joint density under a tuple binder.
    if (translator.productLaw.outputs.length && !formats.active() &&
        integration == IntegrationLevel.full && !pmf) {
        auto products = translator.productLaw;
        if (rawError) return "0";
        if (expectation) {
            string[] moments;
            foreach (output; products.outputs) {
                auto mean = output.mean;
                moments ~= (normalize ? mean : products.evidence*mean).toString;
            }
            auto result = moments.length==1 ? moments[0] : "(" ~ moments.join(",") ~ ")";
            return (raw ? "" : "𝔼[" ~ names.join(",") ~ "] = ") ~ result;
        }
        string[] axes;
        foreach (name; names) axes ~= parameter(name,"ℝ");
        auto result = show(syntax.run(arena,products.distribution(axes,normalize,cdf)));
        if (!cdf) {
            result = "(" ~ result ~ ")";
            foreach (name; names) result ~= "·λ[" ~ name ~ "]";
        }
        return named(result);
    }
    if (plain || scalarLaw || statistics) original = evaluate(program);
    if (scalarLaw && !original.exhausted && !original.lowered) {
        import qsym.orbit : LatticeLaw, latticeLaw;
        LatticeLaw orbit;
        if (latticeLaw(arena, original.bindings, original.reduction.output, orbit,
                           translator.hasOutcomeMarkers ? 1 : 0)) {
            if (rawError) return "0";
            if (expectation) {
                auto value = normalize ? orbit.moment/orbit.mass : orbit.moment;
                return (raw ? "" : "𝔼[" ~ names[0] ~ given ~ "] = ") ~ value.toString;
            }
            if (pmf) return named(orbit.pmf(names[0], normalize));
            return named(cdf ? orbit.cdf(names[0], normalize) : orbit.measure(names[0], normalize, args));
        }
    }
    if (statistics) {
        FiniteStatistics stats;
        if (finiteStatistics(arena,original,translator.hasOutcomeMarkers,stats)) {
            auto normalized = normalize && !translator.hasNormalizedDensity;
            auto failed = stats.error(normalized,noCheck);
            if (rawError) return failed.toString;
            if (raw && failed.one) return "⊥";
            auto mean = stats.expectation(normalized).toString;
            if (raw) return mean;
            auto condition = failed.zero ? given : "|¬error" ~ (args.length ? "," ~ args.join(",") : "");
            return "𝔼[" ~ names[0] ~ condition ~ "] = " ~ mean ~
                (failed.zero ? "" : "\nPr[error] = " ~ failed.toString);
        }
    }
    if (plain) {
        Rational failure;
        auto display = printer();
        auto result = atoms(arena,display,original,names,failure,translator.hasOutcomeMarkers,normalize,pmf,entry.ret);
        if (result.length) return named(result,failure.zero ? null : failure.toString);
    }
    if (numeric &&
        (translator.hasOutcomeMarkers || normalize && !noCheck && !translator.hasNormalizedDensity) &&
        (aliases.length || !translator.hasOutcomeMarkers)) {
        if (original.bindings is null) original = evaluate(program);
        if ((aliases.length || original.bindings.node(original.reduction.output).op == BoundOp.distributionAdd) &&
            !residual(original,16) && soleSuccess(original,translator.hasOutcomeMarkers) == BoundTerm.init) {
            string failure;
            auto display = printer();
            auto result = guardedLaw(arena,display,original,names[0],translator.hasOutcomeMarkers,
                                     expectation && !rawError,cdf && !rawError,failure,pmf);
            if (result.length) {
                if (rawError) return failure;
                if (!expectation) return named(result,failure == "0" ? null : failure);
                if (raw) return failure == "1" ? "⊥" : result;
                auto condition = failure == "0" ? given : "|¬error" ~ (args.length ? "," ~ args.join(",") : "");
                return "𝔼[" ~ names[0] ~ condition ~ "] = " ~ result ~
                    (failure == "0" ? "" : "\nPr[error] = " ~ failure);
            }
        }
    }
    string unnormalized() {
        // atoms() already tried observedSupport, including all expensive
        // finite-codomain integrations. Do not repeat them on a fallback.
        auto result = printer().format(arena,original);
        return "unnormalized outcomes[" ~ names.join(",") ~ given ~ "] = " ~ result;
    }
    // A residual sum, integral or fixed point can occur several times in a
    // symbolic normalization. Keep the original law intact by default.
    bool booleanLaw = plain && isNumericTy(entry.ret) == NumericType.Bool &&
                      integration == IntegrationLevel.full;
    // A recursive Boolean kernel can have a closed first moment even if
    // qsym retains its fixed point as a distribution.
    bool costly;
    if (plain && !translator.hasNormalizedDensity) {
        auto root = original.bindings.node(original.reduction.output).op;
        // observedSupport has already tried to integrate an untagged
        // Boolean bind. Only retry small ones for non-rational weights.
        bool projected = booleanLaw && !translator.hasOutcomeMarkers &&
            (root == BoundOp.distributionBind || root == BoundOp.distributionIntegral);
        if (!booleanLaw || root != BoundOp.apply)
            costly = residual(original, projected ? 2 : 16);
        if (compact && costly) return unnormalized();
    }
    // The old backend conditions main on successful or erroneous termination.
    // If all paths were rejected, checked PSI reports a sure error.
    bool scale = normalize && !translator.hasNormalizedDensity;
    FunctionResult weight;
    if (scale) {
        weight = evaluate(total);
        if (compact && residual(weight)) return unnormalized();
        if (plain && !noCheck && equals(weight,0)) return named("0","1");
        scale = !equals(weight,1);
    }
    auto denominator = scale ? total : "(1:ℝ)";
    auto errorQuery = !scale || noCheck ? errors :
        "(if " ~ total ~ "=0 then (1:ℝ) else " ~ errors ~ "/" ~ total ~ ")";
    if (!plain && !translator.hasOutcomeMarkers && !normalize)
        syntax.inspectType(arena,program);
    auto error = evaluate(errorQuery);
    if (rawError) return show(error);
    bool hasError = !equals(error,0);

    string observe(string expr) {
        return "massD(weightD(λ(psiValue:" ~ ty ~ ")." ~ expr ~ "," ~ successes ~ "))";
    }
    string realValue(Expression type, string value) {
        auto numeric = isNumericTy(type);
        enforce(numeric >= NumericType.Bool && numeric <= NumericType.ℝ,
            text("with ", expectation ? "--expectation" : "--cdf", " switch, '",
                 entry.getName, "' should return real numbers (not '", type, "')"));
        return numeric == NumericType.Bool ? "[" ~ value ~ "]" : "(" ~ value ~ ":ℝ)";
    }
    string divided(string value, string by) {
        // Guard the quotient rather than relying on a zero times an undefined
        // division. The guard also works when the denominator depends on input.
        if (by == "(1:ℝ)") return value;
        return "(if " ~ by ~ "=0 then (0:ℝ) else " ~ value ~ "/(" ~ by ~ "))";
    }
    // A successful path returning a single value contributes its mass at
    // that point. Project this mass instead of printing a distribution bind
    // over a guard and a second copy of the guard in its normalizer.
    if (plain && !costly && integration == IntegrationLevel.full && !original.exhausted) {
        auto display = printer();
        auto atom = soleSuccess(original,translator.hasOutcomeMarkers,arena);
        if (atom == BoundTerm.init && scalarLaw && !aliases.length)
            atom = freshPoint(arena,original,translator.hasOutcomeMarkers);
        string weighted(FunctionResult probability, string point) {
            if (equals(probability,1)) return point;
            auto weight = show(probability);
            if (!(probability.scalarOnly || probability.lowered) ||
                !arena.isNumber(probability.scalar.output)) weight = "(" ~ weight ~ ")";
            return weight ~ "·" ~ point;
        }
        auto failure = !raw && hasError ? show(error,false) : null;
        if (!names.length || atom != BoundTerm.init) {
            auto probability = evaluate(divided(mass,denominator));
            if (!residual(probability)) {
                if (!names.length || equals(probability,0)) return named(show(probability),failure);
                auto point = pointMass(arena,display,original,atom,names,pmf,entry.ret);
                if (point.length) return named(weighted(probability,point),failure);
            }
        } else if (booleanLaw && names.length == 1) {
            string[] terms;
            bool complete = true;
            foreach (i,predicate; ["[¬psiValue]", "[psiValue]"]) {
                auto probability = evaluate(divided(observe(predicate),denominator));
                if (residual(probability)) {
                    complete = false;
                    break;
                }
                if (!equals(probability,0))
                    terms ~= weighted(probability,atomAt(names[0],text(i),pmf));
            }
            if (complete) return named(terms.length ? terms.join("+") : "0",failure);
            if (compact) return unnormalized();
        }
    }
    string result;
    if (expectation && !formats.active() && translator.independentMeans.length) {
        string[] means;
        foreach (m; translator.independentMeans)
            means ~= show(syntax.run(arena,"(" ~ m ~ ":ℝ)"));
        result = "(" ~ means.join(",") ~ ")";
    } else if (!cdf && !formats.active() && translator.gaussianJoint.means.length) {
        auto joint = translator.gaussianJoint;
        if (expectation) {
            string[] means;
            foreach (m; joint.means) {
                auto value = normalize ? m : "(" ~ m ~ ")*(" ~ joint.mass ~ ")";
                means ~= show(syntax.run(arena,"(" ~ value ~ ":ℝ)"));
            }
            result = "(" ~ means.join(",") ~ ")";
        } else {
            string[] coordinates;
            foreach (name; names) coordinates ~= parameter(name,"ℝ");
            result = "(" ~ show(syntax.run(arena,joint.density(coordinates,normalize))) ~ ")";
            foreach (name; names) result ~= "·λ[" ~ name ~ "]";
        }
    } else if (expectation) {
        if (raw && equals(error,1)) return "⊥";
        // After normalizing, E[X | success] = first moment / success mass.
        // With --nonormalize, PSI divides the unscaled moment by 1-error.
        auto by = scale ? mass : hasError ? "(1-" ~ errors ~ ")" : "(1:ℝ)";
        string mean(Expression type, string value) {
            if (integration == IntegrationLevel.full && !hasError &&
                translator.hasNormalizedDensity && translator.analyticMean.length)
                return show(syntax.run(arena,"(" ~ translator.analyticMean ~ ":ℝ)"));
            if (auto fields = type.isTupleTy) {
                enforce(!formats.plot && !formats.casBench, "plotting and CAS export require a scalar expectation");
                string[] values;
                foreach (i; 0 .. fields.length)
                    values ~= mean(fields[i], text("get(", value, ",", i, ")"));
                return "(" ~ values.join(",") ~ (values.length == 1 ? ",)" : ")");
            }
            auto moment = observe(realValue(type,value));
            return show(evaluate(divided(moment,by)));
        }
        result = mean(entry.ret,"psiValue");
    } else if (cdf) {
        string[] conditions;
        auto fields = entry.ret.isTupleTy;
        foreach (i,name; names) {
            auto value = fields ? text("get(psiValue,",i,")") : "psiValue";
            auto coordinate = realValue(fields ? fields[i] : entry.ret,value);
            conditions ~= coordinate ~ "≤" ~ parameter(name,"ℝ");
        }
        auto region = conditions.length ? observe("[" ~ conditions.join("∧") ~ "]") : mass;
        result = show(evaluate(divided(region,denominator)));
    } else {
        auto pdf = scale ? "(if " ~ total ~ "=0 then zeroD(" ~ ty ~
            ") else scaleD(1/" ~ total ~ "," ~ successes ~ "))" : successes;
        auto law = plain && pdf == program ? original : evaluate(pdf);
        if (plain) {
            auto display = printer();
            if (pdf != program) {
                Rational ignored;
                result = atoms(arena,display,law,names,ignored,false,false,pmf,entry.ret);
            }
            if (!result.length && !law.exhausted &&
                law.bindings.node(law.reduction.output).op == BoundOp.distributionDirac)
                result = pointMass(arena,display,law,law.reduction.output,names,pmf,entry.ret);
            if (pmf && !result.length && !law.exhausted)
                result = symbolicMass(arena,display,law,names);
            if (!pmf && !result.length && !law.exhausted && names.length == 1)
                result = densitySum(arena,display,law,names[0]);
            if (!pmf && !result.length && scalarLaw && returnKind == NumericType.ℝ && !aliases.length) {
                if (auto sum = Translator.boundBoxSum(arena,original,translator.hasOutcomeMarkers,normalize)) {
                    auto image = evaluate(sum);
                    if (!image.exhausted) result = densitySum(arena,display,image,names[0]);
                }
            }
            auto fields = entry.ret.isTupleTy;
            bool realImage = fields ? names.length == fields.length && names.length >= 2 :
                scalarLaw && returnKind == NumericType.ℝ;
            if (fields) foreach (i; 0..fields.length) realImage = realImage && isNumericTy(fields[i]) == NumericType.ℝ;
            if (!pmf && !result.length && !original.exhausted && realImage &&
                integration == IntegrationLevel.full && (!scale || !weight.exhausted && (weight.lowered || weight.scalarOnly))) {
                import qsym.ir : Term, Sort;
                import qsym.spec : Parameter;
                import qsym.affinedensity : affineDensity, jointAffineDensity;
                import qsym.simplify : simplify;
                Term[] axes;
                foreach (name; names) {
                    axes ~= arena.variable(Sort.real_,cast(uint)display.scalar.variables.length);
                    display.scalar.variables ~= Parameter(name,Sort.real_);
                }
                Term density;
                Term[] graph;
                Rational[] points;
                auto tagged = translator.hasOutcomeMarkers;
                auto b = original.bindings, root = original.reduction.output;
                if (axes.length == 1 ? affineDensity(arena,b,root,tagged,axes[0],density,points) :
                                       jointAffineDensity(arena,b,root,tagged,axes,density,graph)) {
                    if (scale) {
                        auto z = arena.castTo(weight.scalar.output,Sort.real_);
                        density = arena.mask(arena.nonzero(z),arena.div(density,z));
                    }
                    auto reduced = simplify(arena,density);
                    if (!reduced.exhausted) {
                        result = "(" ~ display.scalar.format(arena,reduced.output) ~ ")";
                        foreach (i,name; names) {
                            if (graph.length && graph[i] != Term.init) {
                                auto value = simplify(arena,graph[i]);
                                if (value.exhausted) { result = null; break; }
                                result ~= "·" ~ atomAt(name,display.scalar.format(arena,value.output),false);
                            } else result ~= "·λ[" ~ name ~ "]";
                        }
                        foreach (point; points) {
                            auto test = "[psiValue=(" ~ point.toString ~ ":ℝ)]";
                            auto probability = evaluate(divided(observe(test),denominator));
                            if (residual(probability)) { result = null; break; }
                            if (equals(probability,0)) continue;
                            auto coefficient = show(probability);
                            if (!(probability.scalarOnly || probability.lowered) ||
                                !arena.isNumber(probability.scalar.output)) coefficient = "(" ~ coefficient ~ ")";
                            result ~= "+" ~ coefficient ~ "·" ~ atomAt(names[0],point.toString,false);
                        }
                    }
                }
            }
        }
        if (!result.length) {
            enforce(!pmf, "--pmf requires a resolved discrete distribution. Use --pdf to inspect the measure.");
            if (names.length == 1) law.outputAxis = names[0];
            result = show(law);
        }
    }
    if (raw) return result;
    if (plain) return named(result,hasError ? show(error,false) : null);
    if (formats.target == "mathematica") {
        auto parameters = args.length ? args.join("_,") ~ "_" : "";
        auto variables = names.length ? names.join("_,") ~ "_" : "";
        auto header = (expectation ? "E[" : "p[") ~ variables ~
            (variables.length && parameters.length ? ", " : "") ~ parameters ~ (expectation ? "] = " : "] := ");
        if (hasError) result ~= (expectation ? "\nPr[error] = " : "\nPr_error[" ~ parameters ~ "] := ") ~ show(error,false);
        return header ~ result;
    }
    if (expectation && hasError) given = "|¬error" ~ (args.length ? "," ~ args.join(",") : "");
    bool parens = !expectation && formats.target.length != 0;
    auto header = (expectation ? "𝔼[" : parens ? "p(" : "p[") ~ names.join(",") ~
        given ~ (parens ? ") = " : "] = ");
    auto suffix = hasError ? "\nPr[error" ~ (!expectation && args.length ? "|" ~ args.join(",") : "") ~
        "] = " ~ show(error,false) : "";
    return header ~ result ~ suffix;
}

// Split a scalar condition only when it is outside every sample binder.
// One branch must be a certain assertion failure, or a zero-mass observation
// in a checked normalized program. Verify that the other returns a normalized
// law under its guard, preserving any singular case.
private string guardedLaw(Arena a, ref FunctionSyntax syntax, FunctionResult law,
                          string axis, bool tagged, bool expectation, bool cdf, out string failure, bool pmf) {
    import qsym.domain : simplifyDomain;
    import qsym.ir : Term, Sort;
    import qsym.simplify : simplify;
    auto b = law.bindings;
    auto ctx = b.empty();
    bool exhausted;
    BoundTerm reduce(BoundTerm t) {
        auto r = b.normalize(t,1024,true);
        exhausted |= r.exhausted;
        return r.output;
    }
    BoundTerm bind(BoundTerm d, BoundTerm k) {
        return reduce(b.distribution(ctx,BoundOp.distributionBind,[d,k]));
    }
    bool certain(Term p, Term[] facts) {
        auto domain = simplifyDomain(a,p,facts);
        if (domain.exhausted || domain.output != a.boolean(true)) return false;
        auto test = simplify(a,p,facts);
        return !test.exhausted && test.output == a.boolean(true);
    }
    // A solved moment can retain guards inside a product. Discharge them
    // only when the facts in this branch imply their entire domain.
    Term scalarUnder(BoundTerm d, Term[] facts) {
        uint budget = 128;
        Term scalar(BoundTerm term) {
            if (!budget) return Term.init;
            --budget;
            auto n = b.node(term);
            if (n.op == BoundOp.scalar) return a.at(n.data);
            if (n.op == BoundOp.primitive) {
                Term[] args;
                foreach (id; [n.a,n.b]) if (id != uint.max) {
                    auto value = scalar(b.at(id));
                    if (value == Term.init) return Term.init;
                    args ~= value;
                }
                return a.viewRebuild(a.at(n.data),args,true);
            }
            if (n.op != BoundOp.guard) return Term.init;
            auto condition = b.node(b.at(n.a));
            if (condition.op != BoundOp.scalar || !certain(a.at(condition.data),facts)) return Term.init;
            return scalar(b.at(n.b));
        }
        return scalar(d);
    }
    Term observedMass(BoundTerm d, Term[] facts) {
        return scalarUnder(reduce(b.distribution(ctx,BoundOp.distributionMass,[d])),facts);
    }
    bool unitMass(BoundTerm d, Term[] facts) {
        auto mass = observedMass(d,facts);
        return mass != Term.init && certain(a.equal(mass,a.real_(1)),facts);
    }
    bool fault(BoundTerm t) {
        auto n = b.node(t);
        if (!tagged) return n.op == BoundOp.distributionZero;
        return n.op == BoundOp.distributionDirac && b.node(b.at(n.a)).op == BoundOp.distributionZero;
    }
    auto element = b.typePool.view(b.type(law.reduction.output)).fields[0];
    auto flatten = b.lambda(b.variable(b.push(ctx,element),0));
    auto valueType = tagged ? b.typePool.view(element).fields[0] : element;
    Sort sort;
    if (!b.typePool.scalarSort(valueType,sort)) return null;
    Term threshold;
    if (cdf) {
        import qsym.spec : Parameter;
        threshold = a.variable(Sort.real_,cast(uint)syntax.scalar.variables.length);
        syntax.scalar.variables ~= Parameter(axis,Sort.real_);
    }
    string projection(BoundTerm distribution, Term[] facts) {
        auto scope_ = b.push(ctx,valueType);
        auto x = b.variable(scope_,0);
        BoundTerm indicator(BoundTerm p) {
            return b.primitive(a.mask(a.boolean(true),a.real_(1)),[p,b.scalar(scope_,a.real_(1))]);
        }
        if (sort == Sort.boolean) x = indicator(x);
        else for (auto s = sort; s != Sort.real_;) {
            auto next = s == Sort.natural ? Sort.integer : s == Sort.integer ? Sort.rational : Sort.real_;
            x = b.primitive(a.castTo(a.variable(s,0),next),[x]);
            s = next;
        }
        if (cdf && sort != Sort.boolean)
            x = indicator(b.primitive(a.le(a.real_(0),threshold),[x,b.scalar(scope_,threshold)]));
        auto weighted = b.distribution(ctx,BoundOp.distributionWeight,[b.lambda(x),distribution]);
        auto m = observedMass(weighted,facts);
        if (m == Term.init) return null;
        auto domain = simplifyDomain(a,m,facts);
        if (domain.exhausted || domain.output != a.boolean(true)) return null;
        auto r = simplify(a,m,facts);
        if (r.exhausted) return null;
        auto value = syntax.scalar.format(a,r.output);
        // The weighted sum can cancel to a low-degree polynomial even
        // when the individual probabilities are best left factored.
        if (expectation && a.view(r.output).op == Op.add) {
            import qsym.simplify : Options;
            Options options;
            options.expandPowers = true;
            auto expanded = simplify(a,r.output,facts,options);
            if (!expanded.exhausted) {
                auto shorter = syntax.scalar.format(a,expanded.output);
                if (shorter.length < value.length) value = shorter;
            }
        }
        if (expectation || sort != Sort.boolean) return value;
        auto rest = simplify(a,a.sub(a.real_(1),a.castTo(r.output,Sort.real_)),facts);
        if (rest.exhausted) return null;
        if (cdf) {
            auto between = a.and_(a.le(a.real_(0),threshold),a.lt(threshold,a.real_(1)));
            auto cumulative = simplify(a,a.add(a.mask(between,a.castTo(rest.output,Sort.real_)),
                                               a.mask(a.le(a.real_(1),threshold),a.real_(1))),facts);
            return cumulative.exhausted ? null : syntax.scalar.format(a,cumulative.output);
        }
        return "(" ~ syntax.scalar.format(a,rest.output) ~ ")·" ~ atomAt(axis,"0",pmf) ~
               "+(" ~ value ~ ")·" ~ atomAt(axis,"1",pmf);
    }
    // Conditioning cancels a common atom weight only where it is nonzero.
    // For a many-to-one continuous observation the remaining domain can
    // exclude a critical value. Keep that guard on both reported quantities.
    string equalWeight() {
        auto root = b.node(law.reduction.output);
        Term valid = a.boolean(true), domain = valid;
        Term[] facts;
        if (root.op == BoundOp.conditional) {
            auto test = b.node(b.at(root.a)), other = b.node(b.at(root.c));
            if (test.op != BoundOp.scalar) return null;
            valid = a.at(test.data);
            if (other.op == BoundOp.guard) {
                auto q = b.node(b.at(other.a));
                if (q.op != BoundOp.scalar) return null;
                domain = a.or_(valid,a.at(q.data));
                other = b.node(b.at(other.b));
            }
            if (other.op != BoundOp.distributionZero) return null;
            facts ~= valid;
            root = b.node(b.at(root.b));
        }
        if (root.op != BoundOp.distributionAdd) return null;
        bool total(Term t, Term[] assumptions) {
            auto d = simplifyDomain(a,t,assumptions);
            return !d.exhausted && d.output == a.boolean(true);
        }
        if (!total(valid,null) || !total(domain,null)) return null;
        uint budget = 128;
        Term weight;
        BoundTerm[] points;
        bool collect(uint id, Term w) {
            if (!budget) return false;
            --budget;
            auto n = b.node(b.at(id));
            switch (n.op) {
                case BoundOp.distributionAdd: return collect(n.a,w) && collect(n.b,w);
                case BoundOp.guard:
                    auto p = scalarUnder(b.at(n.a),facts);
                    return p != Term.init && certain(p,facts) && collect(n.b,w);
                case BoundOp.distributionScale:
                    auto factor = scalarUnder(b.at(n.a),facts);
                    if (factor == Term.init || !total(factor,facts)) return false;
                    return collect(n.b,a.mul(w,factor));
                case BoundOp.distributionDirac:
                    auto point = b.node(b.at(n.a));
                    if (point.op != BoundOp.scalar || !total(a.at(point.data),facts)) return false;
                    if (points.length && w != weight) return false;
                    points ~= b.at(id);
                    weight = w;
                    return true;
                default: return false;
            }
        }
        if (!collect(root.a,a.real_(1)) || !collect(root.b,a.real_(1))) return null;
        auto nz = simplify(a,a.nonzero(weight),facts);
        if (nz.exhausted || !total(nz.output,null)) return null;
        auto success = simplify(a,a.and_(valid,nz.output)), boundary = simplify(a,domain);
        if (success.exhausted || boundary.exhausted) return null;
        auto error = simplify(a,a.mask(a.not_(success.output),a.real_(1)));
        if (error.exhausted) return null;

        auto prob = Rational(cast(long)points.length).inverse;
        string value;
        if (expectation || cdf) {
            BoundTerm sum;
            foreach (point; points) sum = sum == BoundTerm.init ? point :
                b.distribution(ctx,BoundOp.distributionAdd,[sum,point]);
            auto normalized = b.distribution(ctx,BoundOp.distributionScale,[b.scalar(ctx,a.real_(prob)),sum]);
            value = projection(normalized,facts);
            if (!value.length) return null;
        } else {
            string[] terms;
            foreach (point; points) terms ~= prob.toString ~ "·" ~ pointMass(a,syntax,law,point,[axis],pmf);
            value = terms.join("+");
        }
        if (success.output != a.boolean(true) && value != "0")
            value = "if " ~ syntax.scalar.format(a,success.output) ~ " then " ~ value ~ " else 0";
        failure = syntax.scalar.format(a,error.output);
        if (boundary.output != a.boolean(true)) {
            auto guard = "guard(" ~ syntax.scalar.format(a,boundary.output) ~ ",";
            failure = guard ~ failure ~ ")";
            value = guard ~ value ~ ")";
        }
        return value;
    }
    if (!tagged && sort == Sort.real_) {
        auto result = equalWeight();
        if (result.length) return result;
    }
    // Only combine checks along the common prefix. A failure inside
    // one branch of a mixture cannot be promoted to a global precondition.
    auto valid = a.boolean(true);
    uint budget = 32;
    string branch(BoundTerm d, Term[] facts, bool prefix) {
        if (!budget || exhausted || facts.length > 6) return null;
        --budget;
        auto source = d;
        BoundTerm[] continuations;
        auto n = b.node(source);
        while (n.op == BoundOp.distributionBind) {
            continuations ~= b.at(n.b);
            source = b.at(n.a);
            n = b.node(source);
        }
        BoundTerm resume(BoundTerm t) {
            foreach_reverse (k; continuations) t = bind(t,k);
            return t;
        }
        if (n.op == BoundOp.guard) {
            auto p = scalarUnder(b.at(n.a),facts);
            if (p == Term.init || !certain(p,facts)) return null;
            return branch(resume(b.at(n.b)),facts,prefix);
        }
        if (n.op == BoundOp.conditional) {
            auto test = scalarUnder(b.at(n.a),facts);
            if (test == Term.init) return null;
            auto domain = simplifyDomain(a,test,facts);
            if (domain.exhausted || domain.output != a.boolean(true)) return null;
            auto reduced = simplify(a,test,facts);
            if (reduced.exhausted) return null;
            auto p = reduced.output;
            if (p == a.boolean(true) || p == a.boolean(false))
                return branch(resume(b.at(p == a.boolean(true) ? n.b : n.c)),facts,prefix);
            auto yes = resume(b.at(n.b)), no = resume(b.at(n.c));
            if (prefix && (fault(yes) || fault(no))) {
                if (fault(yes)) {
                    yes = no;
                    p = a.not_(p);
                }
                // The original test may be partial outside prior checks.
                // Move its reduced form only if it is total on all inputs.
                auto global = simplifyDomain(a,p);
                if (global.exhausted || global.output != a.boolean(true)) return null;
                auto both = simplify(a,a.and_(valid,p));
                if (both.exhausted || both.output == a.boolean(false)) return null;
                valid = both.output;
                return branch(yes,facts ~ p,true);
            }
            if (!facts.length) return null;
            auto accepted = branch(yes,facts ~ p,false);
            auto rejected = branch(no,facts ~ a.not_(p),false);
            if (!accepted.length || !rejected.length) return null;
            if (accepted == rejected) return accepted;
            return "if " ~ syntax.scalar.format(a,p) ~ " then " ~ accepted ~ " else " ~ rejected;
        }
        if (!facts.length) return null;
        auto part = law;
        bool continuous = n.op == BoundOp.distributionWeight && b.node(b.at(n.b)).op == BoundOp.distributionLebesgue;
        if (sort == Sort.boolean && !continuous) return null;
        if (continuous && sort == Sort.real_) {
            // Check the complete continuation on a fresh symbolic real,
            // not a test value. Only the identity can be removed.
            auto x = a.variable(Sort.real_,cast(uint)syntax.scalar.variables.length);
            auto point = b.distribution(ctx,BoundOp.distributionDirac,[b.scalar(ctx,x)]);
            auto marker = tagged ? b.distribution(ctx,BoundOp.distributionDirac,[point]) : point;
            if (resume(point) != marker) return null;
            auto f = b.node(b.at(n.a));
            if (f.op != BoundOp.lambda) return null;
            // A partial argument can leave a guard on a bound or on the
            // density coefficient. Test it at the same arbitrary coordinate.
            uint remaining = 128;
            BoundTerm restrict(BoundTerm t) {
                if (!remaining) return BoundTerm.init;
                --remaining;
                auto body = b.node(t);
                if (body.op == BoundOp.guard) {
                    auto test = reduce(b.apply(b.lambda(b.at(body.a)),b.scalar(ctx,x)));
                    auto condition = scalarUnder(test,facts);
                    if (condition == Term.init || !certain(condition,facts)) return BoundTerm.init;
                    return restrict(b.at(body.b));
                }
                if (body.op != BoundOp.primitive) return t;
                BoundTerm[] args;
                foreach (id; [body.a,body.b]) if (id != uint.max) {
                    auto arg = restrict(b.at(id));
                    if (arg == BoundTerm.init) return arg;
                    args ~= arg;
                }
                return b.primitive(a.at(body.data),args);
            }
            auto body = restrict(b.at(f.a));
            if (body == BoundTerm.init) return null;
            source = b.distribution(ctx,n.op,[b.lambda(body),b.at(n.b)]);
            if (!unitMass(source,facts)) return null;
            part.reduction.output = source;
        } else {
            auto ok = tagged ? bind(d,flatten) : d;
            if (!unitMass(d,facts) || tagged && !unitMass(ok,facts)) return null;
            part.reduction.output = ok;
        }
        if (expectation || cdf || sort == Sort.boolean) return projection(part.reduction.output,facts);
        if (b.node(part.reduction.output).op == BoundOp.distributionDirac)
            return pointMass(a,syntax,law,part.reduction.output,[axis],pmf);
        if (pmf) return symbolicMass(a,syntax,part,[axis]);
        if (residual(part)) return null;
        part.outputAxis = axis;
        return syntax.format(a,part);
    }
    auto result = branch(law.reduction.output,null,true);
    if (exhausted || !result.length) return null;
    auto error = simplify(a,a.mask(a.not_(valid),a.real_(1)));
    if (error.exhausted) return null;
    failure = syntax.scalar.format(a,error.output);
    return valid == a.boolean(true) ? result :
        "if " ~ syntax.scalar.format(a,valid) ~ " then " ~ result ~ " else 0";
}

// A finite tree can have symbolic coefficients, for example at a free
// binomial parameter. Only replace point measures in a fully atomic tree.
// Never drop a continuous leaf or expand the distribution inside an atom.
private string symbolicMass(Arena arena, ref FunctionSyntax syntax, FunctionResult law, string[] names) {
    auto b = law.bindings;
    uint budget = 512;
    string read(uint id) {
        if (!budget) return null;
        --budget;
        auto node = b.node(b.at(id));
        switch (node.op) {
            case BoundOp.distributionDirac:
                return pointMass(arena,syntax,law,b.at(id),names,true);
            case BoundOp.distributionZero:
                return "0";
            case BoundOp.distributionAdd:
                auto left = read(node.a), right = read(node.b);
                return left.length && right.length ? left ~ "+" ~ right : null;
            case BoundOp.distributionScale:
                auto c = b.node(b.at(node.a));
                if (c.op != BoundOp.scalar) return null;
                auto body = read(node.b);
                if (!body.length) return null;
                if (b.node(b.at(node.b)).op == BoundOp.distributionAdd) body = "(" ~ body ~ ")";
                auto t = arena.at(c.data);
                auto q = syntax.scalar.format(arena,t);
                if (!arena.isNumber(t)) q = "(" ~ q ~ ")";
                return q ~ "·" ~ body;
            default: return null;
        }
    }
    return read(law.reduction.output.id);
}

// Keep the output coordinate at every Lebesgue leaf of a scaled mixture.
// Only collect concrete scales; an undefined symbolic coefficient must not
// disappear, even when its associated measure is zero.
private string densitySum(Arena arena, ref FunctionSyntax syntax, FunctionResult law, string axis) {
    auto b = law.bindings;
    string[] terms;
    uint budget = 128;
    bool literal(uint id, out Rational value) {
        import qsym.ir : Builtin;
        auto n = b.node(b.at(id));
        if (n.op != BoundOp.scalar) return false;
        auto t = arena.at(n.data);
        while (!arena.isNumber(t)) {
            auto op = arena.view(t);
            if (op.op != Op.builtin || op.value < Builtin.castNZ || op.value > Builtin.castQR)
                return false;
            t = arena.viewChild(t,0);
        }
        auto number = arena.number(t);
        value = number.re;
        return number.im.zero;
    }
    bool visit(BoundTerm term, Rational scale) {
        if (!budget) return false;
        --budget;
        auto n = b.node(term);
        switch (n.op) {
            case BoundOp.distributionZero: return true;
            case BoundOp.distributionAdd:
                return visit(b.at(n.a),scale) && visit(b.at(n.b),scale);
            case BoundOp.distributionScale:
                Rational weight;
                if (!literal(n.a,weight)) return false;
                return visit(b.at(n.b),scale * weight);
            case BoundOp.distributionDirac:
                Rational x;
                if (!literal(n.a,x)) return false;
                if (!scale.zero) terms ~= (scale.one ? "" : scale.toString ~ "·") ~
                    "δ(" ~ x.toString ~ ")[" ~ axis ~ "]";
                return true;
            case BoundOp.distributionBind:
                // An identity callback leaves the sampled coordinate intact.
                auto f = b.node(b.at(n.b));
                if (f.op != BoundOp.lambda) return false;
                auto d = b.node(b.at(f.a));
                if (d.op != BoundOp.distributionDirac) return false;
                auto x = b.node(b.at(d.a));
                return x.op == BoundOp.variable && x.data == 0 && visit(b.at(n.a),scale);
            case BoundOp.distributionWeight:
                if (b.node(b.at(n.b)).op != BoundOp.distributionLebesgue) return false;
                auto f = b.node(b.at(n.a));
                Rational c;
                if (f.op == BoundOp.lambda && literal(f.a,c) && c.zero) return true;
                // A mixture of uniforms carries one factor for the branch
                // and another for the interval density. Combine the two
                // exact rationals while retaining the original predicate.
                if (!scale.one && f.op == BoundOp.lambda) {
                    import qsym.ir : Builtin;
                    auto body = b.node(b.at(f.a));
                    while (body.op == BoundOp.primitive) {
                        auto op = arena.view(arena.at(body.data));
                        if (op.op == Op.mask && literal(body.b,c) && !c.one && !c.zero) {
                            auto pred = b.at(body.a);
                            auto one = b.scalar(b.context(pred),arena.real_(1));
                            auto unit = b.primitive(arena.mask(arena.boolean(true),arena.real_(1)),[pred,one]);
                            term = b.distribution(b.context(term),n.op,[b.lambda(unit),b.at(n.b)]);
                            scale = scale * c;
                            break;
                        }
                        if (op.op != Op.builtin || op.value < Builtin.castNZ || op.value > Builtin.castQR)
                            break;
                        body = b.node(b.at(body.a));
                    }
                }
                auto part = law;
                part.reduction.output = term;
                part.outputAxis = axis;
                auto density = syntax.format(arena,part);
                // The density is already a product with a grouped scalar.
                terms ~= scale.one ? density : scale.toString ~ "·" ~ density;
                return true;
            default: return false;
        }
    }
    if (!visit(law.reduction.output,Rational(1))) return null;
    return terms.length ? terms.join("+") : "0";
}

// At a terminal query a bind may hide a point independent of every
// sample. Scalar nodes are already closed over bound variables. For a
// distribution value require an exact round trip through the empty scope.
// Compute the probability from the whole original kernel, including all
// guards, likelihoods and errors. A branch need never emit its candidate.
private BoundTerm soleSuccess(FunctionResult law, bool tagged, Arena arena = null) {
    auto b = law.bindings;
    auto stack = [law.reduction.output.id];
    BoundTerm point;
    bool[uint] seen;
    while (stack.length) {
        auto id = stack[$ - 1];
        stack.length--;
        if (id in seen) continue;
        seen[id] = true;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionZero: break;
            case BoundOp.distributionScale, BoundOp.distributionWeight: stack ~= n.b; break;
            case BoundOp.distributionBind, BoundOp.distributionIntegral: {
                if (!arena) return BoundTerm.init;
                auto fn = b.node(b.at(n.op == BoundOp.distributionBind ? n.b : n.a));
                if (fn.op != BoundOp.lambda) return BoundTerm.init;
                stack ~= fn.a;
                break;
            }
            case BoundOp.distributionAdd: stack ~= [n.a,n.b]; break;
            case BoundOp.conditional: stack ~= [n.b,n.c]; break;
            case BoundOp.distributionDirac:
                auto atom = b.at(tagged ? n.a : id);
                if (b.node(atom).op == BoundOp.distributionZero) break;
                if (b.node(atom).op != BoundOp.distributionDirac) return BoundTerm.init;
                if (b.context(atom) != b.empty()) {
                    auto value = b.node(b.at(b.node(atom).a));
                    if (!arena) return BoundTerm.init;
                    if (value.op == BoundOp.scalar) {
                        auto scalar = b.scalar(b.empty(),arena.at(value.data));
                        atom = b.distribution(b.empty(),BoundOp.distributionDirac,[scalar]);
                    } else {
                        // Never move a captured sample into the returned
                        // law. An occurrence of any local changes to ⊥
                        // under substitution and fails the equality test.
                        import qsym.ir : Sort;
                        import qsym.types : TypeKind;
                        auto ctx = b.context(atom);
                        auto ty = b.type(b.at(b.node(atom).a));
                        if (b.typePool.view(ty).kind != TypeKind.distribution || b.depth(ctx) > 16)
                            return BoundTerm.init;
                        BoundTerm[] absent;
                        foreach (i; 0..b.depth(ctx)) {
                            auto input = b.type(b.variable(ctx,i));
                            Sort sort;
                            if (!b.typePool.scalarSort(input,sort) || sort != Sort.real_) return BoundTerm.init;
                            absent ~= b.bottom(b.empty(),input);
                        }
                        auto closed = b.substitute(atom,b.empty(),absent);
                        if (b.rename(closed,ctx,[]) != atom) return BoundTerm.init;
                        atom = closed;
                    }
                }
                if (point != BoundTerm.init && point != atom) return BoundTerm.init;
                point = atom;
                break;
            default: return BoundTerm.init;
        }
    }
    return point;
}

// A deterministic computation after continuous samples may still refer to
// their binders. Open each one at a fresh real variable. Retain only an
// unconditional literal point, so no sampled value can escape. Its mass
// and all error outcomes are evaluated from the original program above.
private BoundTerm freshPoint(Arena arena, FunctionResult law, bool tagged) {
    import qsym.ir : Sort;
    auto b = law.bindings;
    auto t = law.reduction.output;
    foreach (i; 0u..6) {
        auto bind = b.node(t);
        if (bind.op != BoundOp.distributionBind) break;
        auto source = b.node(b.at(bind.a));
        auto k = b.node(b.at(bind.b));
        if (source.op != BoundOp.distributionWeight ||
            b.node(b.at(source.b)).op != BoundOp.distributionLebesgue ||
            k.op != BoundOp.lambda) return BoundTerm.init;
        if (!i && b.node(b.at(k.a)).op != BoundOp.distributionBind) return BoundTerm.init;
        auto x = b.scalar(b.empty(),arena.variable(Sort.real_,i));
        auto after = b.normalize(b.beta(b.at(k.a),x),1024,true);
        if (after.exhausted) return BoundTerm.init;
        t = after.output;
    }
    if (tagged) {
        if (b.node(t).op != BoundOp.distributionDirac) return BoundTerm.init;
        t = b.at(b.node(t).a);
    }
    if (b.node(t).op != BoundOp.distributionDirac) return BoundTerm.init;
    auto v = b.node(b.at(b.node(t).a));
    if (v.op != BoundOp.scalar || !arena.isNumber(arena.at(v.data))) return BoundTerm.init;
    return t;
}

// Bound the optional display work by both integral count and DAG size.
// A single integral can contain a large discrete mixture. Explicit --pdf
// queries still request normalization even when this shortcut is skipped.
private bool residual(FunctionResult result, uint integralBudget = 0) {
    if (result.exhausted) return true;
    if (result.scalarOnly || result.lowered) return false;
    auto b = result.bindings;
    auto stack = [result.reduction.output.id];
    bool[uint] seen;
    while (stack.length) {
        auto id = stack[$ - 1];
        stack.length--;
        if (id in seen) continue;
        if (seen.length >= 512) return true;
        seen[id] = true;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionIntegral, BoundOp.distributionBind, BoundOp.distributionMass:
                if (!integralBudget) return true;
                --integralBudget;
                goto default;
            case BoundOp.fixed, BoundOp.summation, BoundOp.limit, BoundOp.finiteSum,
                 BoundOp.distributionSum, BoundOp.distributionKernel, BoundOp.distributionFixed,
                 BoundOp.distributionRetry:
                return true;
            default:
                foreach (child; [n.a,n.b,n.c])
                    if (child != uint.max) stack ~= child;
        }
    }
    return false;
}

// Match the legacy syntax for finite numeric laws, including a product of
// point masses for each component of a tuple. Preserve a residual qsym
// expression for values that cannot be represented in that syntax.
private string atoms(Arena arena, ref FunctionSyntax syntax, FunctionResult law, string[] names,
                     out Rational failure, bool tagged, bool normalize, bool pmf, Expression resultType) {
    import qsymarrayresults : containsArray, expandArrays;
    WeightedAtom[] support;
    Rational total;
    bool arrays = containsArray(resultType);
    if (!observedAtoms(arena,law,tagged,support,total,failure,arrays)) return null;
    if (arrays && !expandArrays(arena,law,resultType,support)) return null;
    if (normalize && !total.one) {
        if (total.zero) {
            if (!noCheck) failure = Rational(1);
            return "0";
        }
        if (!noCheck) failure = failure / total;
        foreach (ref atom; support) atom.weight = atom.weight / total;
    }
    string[] terms;
    foreach (atom; support) {
        if (!names.length) {
            terms ~= atom.weight.toString;
            continue;
        }
        auto point = pointMass(arena,syntax,law,atom.dirac,names,pmf,resultType);
        if (!point.length) return null;
        terms ~= atom.weight.one ? point : atom.weight.toString ~ "·" ~ point;
    }
    return terms.length ? terms.join("+") : "0";
}

private string atomAt(string axis, string value, bool pmf) {
    return pmf ? "[" ~ axis ~ "=" ~ value ~ "]" : unaryCall("δ",value) ~ "[" ~ axis ~ "]";
}

private string pointMass(Arena arena, ref FunctionSyntax syntax, FunctionResult law,
                         BoundTerm dirac, string[] names, bool pmf, Expression resultType = null) {
    auto b = law.bindings;
    auto point = b.at(b.node(dirac).a);
    auto part = law;
    part.outputAxis = null;
    import qsym.types : TypeKind;
    if (names.length == 1 && b.typePool.view(b.type(point)).kind == TypeKind.distribution) {
        // A checked infer tags successful draws. Unwrap this identity
        // injection only for an actual PSI Distribution[ℝ]. The same
        // qsym shape can denote a genuine law of distributions.
        import ast.expression : CallExp, Identifier;
        import ast.semantic_ : isPreludeSymbol;
        import ast.type : ℝ;
        auto ty = cast(CallExp)resultType;
        if (ty && ty.isSquare && ty.arg is ℝ() && isPreludeSymbol(cast(Identifier)ty.e) == "Distribution") {
            bool successInjection(BoundTerm f) {
                foreach (op; [BoundOp.lambda, BoundOp.distributionDirac, BoundOp.distributionDirac]) {
                    auto n = b.node(f);
                    if (n.op != op) return false;
                    f = b.at(n.a);
                }
                auto x = b.node(f);
                return x.op == BoundOp.variable && !x.data;
            }
            auto inner = point;
            auto n = b.node(inner);
            if (n.op == BoundOp.distributionScale) {
                auto w = b.node(b.at(n.a));
                if (w.op == BoundOp.scalar && arena.isNumber(arena.at(w.data)) &&
                    arena.number(arena.at(w.data)) == Number(1)) {
                    inner = b.at(n.b);
                    n = b.node(inner);
                }
            }
            if (n.op == BoundOp.distributionBind && successInjection(b.at(n.b)))
                inner = b.at(n.a);
            auto source = b.node(inner);
            if (source.op == BoundOp.distributionWeight &&
                b.node(b.at(source.b)).op == BoundOp.distributionLebesgue) {
                part.reduction.output = inner;
                return atomAt(names[0],syntax.format(arena,part),pmf);
            }
        }
        // Display a returned law as a single point, collecting its inner atoms.
        if (pmf) {
            part.reduction.output = point;
            return atomAt(names[0],syntax.formatOutcomes(arena,part),true);
        }
        part.reduction.output = dirac;
        return syntax.formatOutcomes(arena,part) ~ "[" ~ names[0] ~ "]";
    }
    // A returned nullary PSI function takes the single value of Unit.
    // Reduce its body at that argument, then restore the binder. Keep
    // both the function and the surrounding point in the displayed law.
    if (names.length == 1 && b.node(point).op == BoundOp.lambda && b.context(point) == b.empty()) {
        auto body = b.at(b.node(point).a);
        auto context = b.context(body);
        auto input = b.type(b.variable(context,0));
        if (b.typePool.view(input).kind == TypeKind.unit) {
            auto unit = b.tuple(b.empty(),[],input);
            auto reduced = b.normalize(b.beta(body,unit),1024,true);
            if (!reduced.exhausted) {
                import qsym.finite : finiteSupport;
                WeightedAtom[] support;
                if (finiteSupport(arena,b,reduced.output,support) && support.length &&
                    support.length <= 32) {
                    BoundTerm sum;
                    foreach (atom; support) {
                        auto term = atom.dirac;
                        if (!atom.weight.one) {
                            auto w = b.scalar(b.empty(),arena.real_(atom.weight));
                            term = b.distribution(b.empty(),BoundOp.distributionScale,[w,term]);
                        }
                        sum = sum == BoundTerm.init ? term :
                            b.distribution(b.empty(),BoundOp.distributionAdd,[sum,term]);
                    }
                    auto value = b.lambda(b.rename(sum,context,[]));
                    if (b.type(value) == b.type(point)) point = value;
                }
            }
        }
    }
    return formatPoint(arena,syntax,law,point,names,pmf);
}

// A presentation-only operation on an already identified point. Preserve
// type annotations inside tuples and print one factor per named coordinate.
string formatPoint(Arena arena, ref FunctionSyntax syntax, FunctionResult law,
                   BoundTerm point, string[] names, bool pmf = false) {
    auto b = law.bindings;
    auto part = law;
    part.outputAxis = null;
    string field(BoundTerm term) {
        auto n = b.node(term);
        if (n.op == BoundOp.scalar) {
            auto t = arena.at(n.data);
            auto q = arena.view(t);
            if (q.op == Op.boolLit) return q.value ? "1" : "0";
            return syntax.scalar.format(arena,t);
        }
        part.reduction.output = term;
        return syntax.format(arena,part);
    }
    if (!names.length) return "1";
    if (names.length == 1) return atomAt(names[0],field(point),pmf);
    string[] factors;
    foreach (name; names) {
        auto node = b.node(point);
        if (node.op != BoundOp.pair && node.op != BoundOp.vectorCons) return null;
        factors ~= atomAt(name,field(b.at(node.a)),pmf);
        point = b.at(node.b);
    }
    if (b.node(point).op != BoundOp.unit && b.node(point).op != BoundOp.vectorNil) return null;
    return factors.join("·");
}
