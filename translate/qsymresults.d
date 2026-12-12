// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymresults;

import ast.declaration : FunctionDef;
import ast.expression : Expression;
import ast.type : NumericType, isNumericTy;
import astopt : noCheck;
import qsym.binding : IntegrationLevel, BoundOp, BoundTerm;
import qsym.finite : WeightedAtom, observedSupport;
import qsym.functional : FunctionSyntax, FunctionResult;
import qsym.ir : Arena, Builtin, Number, Op, Session;
import qsymformats : Formats;
import qsymtranslate : Translator, Env;
import std.array : join, replace;
import std.conv : text;
import std.exception : enforce;

// A PSI query observes the terminal kernel. Successes and assertion errors
// retain separate mass. A rejected observation contributes to neither.
string queryResult(FunctionDef entry, bool expectation, bool cdf, bool raw,
                   bool rawError, bool noNormalize,
                   Formats formats = Formats.init, string path = null,
                   IntegrationLevel integration = IntegrationLevel.full) {
    auto session = Session.open();
    auto arena = session.arena;
    FunctionSyntax syntax;
    syntax.integration = integration;
    auto translator = new Translator;
    translator.preferPushforward = expectation || cdf || rawError;
    auto program = translator.translate(entry);
    auto names = entry.retNames;
    bool normalize = entry.getName == "main" && !noNormalize;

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

    string show(FunctionResult result, bool primary = true) {
        if (formats.active()) {
            auto fmt = formats;
            fmt.aliases = aliases;
            if (!primary) fmt.plot = fmt.casBench = false;
            return fmt.render(arena,syntax,result,path,names.length == 1 ? names[0] : "x");
        }
        auto output = syntax.format(arena,result);
        foreach (symbol,name; aliases) output = output.replace(symbol,name);
        return output;
    }
    bool equals(FunctionResult result, long value) {
        return !result.exhausted && (result.scalarOnly || result.lowered)
            && arena.isNumber(result.scalar.output) && arena.number(result.scalar.output) == Number(value);
    }
    // The old backend conditions main on successful or erroneous termination.
    // If all paths were rejected, checked PSI reports a sure error.
    bool scale = normalize && !translator.hasNormalizedDensity && !equals(syntax.run(arena,total),1);
    auto denominator = scale ? total : "(1:ℝ)";
    auto errorQuery = !scale || noCheck ? errors :
        "(if " ~ total ~ "=0 then (1:ℝ) else " ~ errors ~ "/" ~ total ~ ")";
    if (!translator.hasOutcomeMarkers && !normalize)
        syntax.inspectType(arena,program);
    auto error = syntax.run(arena,errorQuery);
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
    string result;
    if (expectation) {
        if (raw && equals(error,1)) return "⊥";
        // After normalizing, E[X | success] = first moment / success mass.
        // With --nonormalize, PSI divides the unscaled moment by 1-error.
        auto by = scale ? mass : hasError ? "(1-" ~ errors ~ ")" : "(1:ℝ)";
        string mean(Expression type, string value) {
            if (auto fields = type.isTupleTy) {
                enforce(!formats.plot && !formats.casBench, "plotting and CAS export require a scalar expectation");
                string[] values;
                foreach (i; 0 .. fields.length)
                    values ~= mean(fields[i], text("get(", value, ",", i, ")"));
                return "(" ~ values.join(",") ~ (values.length == 1 ? ",)" : ")");
            }
            auto moment = observe(realValue(type,value));
            return show(syntax.run(arena,divided(moment,by)));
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
        result = show(syntax.run(arena,divided(region,denominator)));
    } else {
        auto pdf = scale ? "(if " ~ total ~ "=0 then zeroD(" ~ ty ~
            ") else scaleD(1/" ~ total ~ "," ~ successes ~ "))" : successes;
        auto law = syntax.run(arena,pdf);
        if (!formats.active()) result = atoms(arena,syntax,law,names);
        if (!result.length) {
            if (names.length == 1) law.outputAxis = names[0];
            result = show(law);
        }
    }
    if (raw) return result;
    auto given = args.join(",");
    if (formats.target == "mathematica") {
        auto parameters = args.length ? args.join("_,") ~ "_" : "";
        auto variables = names.length ? names.join("_,") ~ "_" : "";
        auto header = (expectation ? "E[" : "p[") ~ variables ~
            (variables.length && parameters.length ? ", " : "") ~ parameters ~ (expectation ? "] = " : "] := ");
        if (hasError) result ~= (expectation ? "\nPr[error] = " : "\nPr_error[" ~ parameters ~ "] := ") ~ show(error,false);
        return header ~ result;
    }
    if (expectation && hasError) given = "¬error" ~ (given.length ? "," ~ given : "");
    bool parens = !expectation && formats.target.length != 0;
    auto header = (expectation ? "𝔼[" : parens ? "p(" : "p[") ~ names.join(",") ~
        (given.length ? "|" ~ given : "") ~ (parens ? ") = " : "] = ");
    auto suffix = hasError ? "\nPr[error" ~ (!expectation && args.length ? "|" ~ args.join(",") : "") ~
        "] = " ~ show(error,false) : "";
    return header ~ result ~ suffix;
}

// Match the legacy syntax for finite numeric laws, including a product of
// point masses for each component of a tuple. Preserve a residual qsym
// expression for values that cannot be represented in that syntax.
private string atoms(Arena arena, ref FunctionSyntax syntax, FunctionResult law, string[] names) {
    auto b = law.bindings;
    WeightedAtom[] support;
    if (law.exhausted || b is null || !observedSupport(arena,b,law.reduction.output,support))
        return null;
    // Marginal returns one distribution-valued point. Collect its inner
    // weights at the same terminal boundary as the ordinary output view.
    import qsym.types : TypeKind;
    if (names.length == 1 && support.length &&
        b.typePool.view(b.type(b.at(b.node(support[0].dirac).a))).kind == TypeKind.distribution) {
        string[] rows;
        foreach (atom; support) {
            auto one = law;
            one.reduction.output = atom.dirac;
            auto prefix = atom.weight.one ? "" : atom.weight.toString ~ "·";
            rows ~= prefix ~ syntax.formatOutcomes(arena,one) ~ "[" ~ names[0] ~ "]";
        }
        return rows.join("+");
    }
    string literal(BoundTerm term) {
        auto n = b.node(term);
        if (n.op != BoundOp.scalar) return null;
        auto t = arena.at(n.data);
        for (;;) {
            auto q = arena.view(t);
            if (q.op == Op.boolLit) return q.value ? "1" : "0";
            if (arena.isNumber(t)) {
                auto value = arena.number(t);
                return value.im.zero ? value.re.toString : null;
            }
            if (q.op != Op.builtin || q.value < Builtin.castNZ || q.value > Builtin.castQR)
                return null;
            t = arena.viewChild(t,0);
        }
    }
    string[] terms;
    foreach (atom; support) {
        auto point = b.at(b.node(atom.dirac).a);
        string[] factors;
        if (!atom.weight.one || !names.length) factors ~= atom.weight.toString;
        bool tuple = b.node(point).op == BoundOp.pair || b.node(point).op == BoundOp.vectorCons;
        if (!tuple && names.length > 1) return null;
        foreach (name; names) {
            auto node = b.node(point);
            if (tuple && node.op != BoundOp.pair && node.op != BoundOp.vectorCons) return null;
            auto value = literal(tuple ? b.at(node.a) : point);
            if (!value.length) return null;
            factors ~= "δ(" ~ value ~ ")[" ~ name ~ "]";
            if (tuple) point = b.at(node.b);
        }
        if (tuple && b.node(point).op != BoundOp.unit && b.node(point).op != BoundOp.vectorNil) return null;
        terms ~= factors.join("·");
    }
    return terms.length ? terms.join("+") : "0";
}
