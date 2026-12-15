// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymformats;

import ast.declaration : FunctionDef;
import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.functional : FunctionSyntax, FunctionResult;
import qsym.ir;
import qsym.types : TypeKind;
import std.algorithm : canFind, startsWith;
import std.conv : to;
import std.exception : enforce;

struct Formats {
    string target, plotRange = "[-10:10]", plotFile;
    bool plot, casBench;
    string[string] aliases;

    bool parse(string arg) {
        switch (arg) {
            case "--gnuplot", "--matlab", "--maple", "--mathematica",
                 "--python", "--sympy", "--lisp":
                target = arg[2 .. $];
                return true;
            case "--casbench":
                casBench = true;
                return true;
            case "--plot":
                plot = true;
                return true;
            default:
                if (arg.startsWith("--plot=")) {
                    plotRange = arg["--plot=".length .. $];
                    checkRange();
                    plot = true;
                    return true;
                }
                if (arg.startsWith("--plot-file=")) {
                    plotFile = arg["--plot-file=".length .. $];
                    enforce(plotFile.length, "--plot-file requires a path");
                    plot = true;
                    return true;
                }
                return false;
        }
    }

    private void checkRange() const {
        import std.algorithm : all;
        import std.array : split;
        import std.ascii : isDigit;
        static bool decimal(string s) {
            auto parts = (s.startsWith("-") ? s[1..$] : s).split(".");
            return parts.length > 0 && parts.length <= 2 && parts.all!(p => p.length && p.all!isDigit);
        }
        enum message = "plot range must be [l:r] with decimal bounds";
        enforce(plotRange.length >= 5 && plotRange[0] == '[' && plotRange[$-1] == ']', message);
        auto bounds = plotRange[1..$-1].split(":");
        enforce(bounds.length == 2 && bounds.all!decimal, message);
    }

    bool active() const { return target.length != 0 || plot || casBench; }

    // Share the terminal observation with ordinary output and proof export.
    // When an input parameter remains symbolic, request the defining score
    // from qsym on the same typed program. The printer only sees qsym IR.
    string query(Arena a, FunctionSyntax syntax, FunctionResult result, FunctionDef entry,
                 bool markers, string path, bool expectation, bool cdf, bool rawError,
                 bool noNormalize, bool raw) {
        import qsym.formatquery : Query, project;
        import qsym.report : queryReport;
        import std.array : join;
        import std.string : replace;
        auto normalize = entry.getName == "main" && !noNormalize;
        enum variable = "psiOutputAxis";
        auto report = queryReport(a,result,markers,variable,expectation && !rawError,rawError,normalize,&syntax,markers);
        auto names = entry.retNames;
        string[] inputs;
        foreach (p; entry.params) inputs ~= p.getName;
        auto axis = names.join(",");
        auto fmt = this;
        Term threshold;
        if (!rawError && !expectation) {
            enforce(names.length == 1 && !report.law.coordinates.length &&
                    !report.relation.startsWith("View"), "external output requires a univariate scalar law");
            // The PSI checker appends primes to disambiguate return names.
            // Use a portable numbered suffix when a parameter owns the stem.
            while (axis.length && axis[$-1] == '\'') axis = axis[0..$-1];
            if (!axis.length) axis = "x";
            auto preferred = axis;
            uint suffix;
            while (inputs.canFind(axis)) axis = preferred ~ to!string(++suffix);
            if (cdf || report.law.density.length || report.law.values.length || report.law.scalarPMF.length) {
                threshold = a.variable(Sort.real_,cast(uint)syntax.scalar.variables.length);
                syntax.declare(variable ~ ":ℝ");
                fmt.aliases = aliases.dup;
                fmt.aliases[variable] = axis;
            }
        }
        FunctionResult expression(Query kind) {
            string source;
            final switch (kind) {
                case Query.error: source = report.law.error; break;
                case Query.mean:
                    source = report.law.mean;
                    enforce(source.length || !report.law.literal.length,
                            "the reported measure has no scalar expectation");
                    break;
                case Query.cdf: source = report.pointView(variable,true); break;
                case Query.measure:
                    source = report.law.density.length ? report.law.density.replace("@axis@",variable)
                           : report.law.scalarPMF.length ? report.law.scalarPMF
                                                       : report.pointView(variable);
                    break;
            }
            auto value = source.length ? syntax.run(a,source)
                                       : project(a,result,markers,kind,normalize,threshold);
            enforce(!value.exhausted, "simplification budget exhausted during external output");
            return value;
        }
        auto kind = rawError ? Query.error : expectation ? Query.mean : cdf ? Query.cdf : Query.measure;
        auto value = expression(kind);
        // Isolated atoms are easily missed on a plot grid. Use the matching
        // CDF for plotting while keeping the PMF in any simultaneous export.
        if (plot && kind == Query.measure && (report.law.scalarPMF.length || report.law.values.length)) {
            auto curve = expression(Query.cdf);
            auto printer = Printer("gnuplot",a,syntax,curve.bindings,fmt.aliases,axis,true);
            auto graph = printer.render(curve);
            draw(graph,printer.names.length);
            fmt.plot = false;
        }
        auto answer = fmt.render(a,syntax,value,path,axis);
        if (raw || rawError) return answer;
        string error;
        if (markers || report.law.error.length && report.law.error != "0") {
            auto failed = expression(Query.error);
            fmt.plot = fmt.casBench = false;
            error = fmt.render(a,syntax,failed,path);
            if (error == "0") error = null;
        }
        if (target == "mathematica") {
            auto args = inputs.length ? inputs.join("_,") ~ "_" : "";
            auto head = expectation ? "E[" : "p[";
            head ~= axis ~ "_" ~ (args.length ? ", " ~ args : "") ~ (expectation ? "] = " : "] := ");
            return head ~ answer ~ (error.length ? "\nPr_error[" ~ args ~ "] := " ~ error : "");
        }
        auto given = inputs.length ? "|" ~ inputs.join(",") : "";
        if (expectation && error.length) given = "|¬error" ~ (inputs.length ? "," ~ inputs.join(",") : "");
        auto header = expectation ? "𝔼[" ~ axis ~ given ~ "] = " : "p(" ~ axis ~ given ~ ") = ";
        return header ~ answer ~ (error.length ? "\nPr[error] = " ~ error : "");
    }

    string render(Arena a, ref FunctionSyntax syntax, ref FunctionResult result,
                  string path = null, string axis = null) {
        if (!axis.length) axis = result.outputAxis.length ? result.outputAxis : "x";
        // A free scalar may have the same name as the preferred axis,
        // e.g. rendering δ(x+2) must keep two distinct variables.
        auto preferred = axis;
        uint suffix;
        bool taken() {
            foreach (free; syntax.scalar.variables)
                if (aliases.get(free.name,free.name) == axis) return true;
            return false;
        }
        while (taken()) axis = preferred ~ to!string(++suffix);
        string value;
        if (target.length) {
            auto printer = Printer(target, a, syntax, result.bindings, aliases, axis);
            value = printer.render(result);
        } else {
            import qsymarguments : namedSyntax;
            value = namedSyntax(syntax,aliases).format(a,result);
        }
        if (plot) {
            auto printer = Printer("gnuplot", a, syntax, result.bindings, aliases, axis, true);
            auto expression = printer.render(result);
            draw(expression, printer.names.length);
        }
        if (casBench) {
            import std.file : thisExePath, mkdirRecurse, write;
            import std.path : baseName, buildPath, dirName;
            enforce(path.length, "--casbench requires a PSI input file");
            immutable string[string] extensions = ["gnuplot":"gnu", "matlab":"m", "maple":"mpl",
                "mathematica":"m", "python":"py", "sympy":"py", "lisp":"lisp", "default_":"dexpr"];
            auto language = target.length ? target : "default_";
            auto directory = buildPath(dirName(thisExePath), "test", "benchmarks", "casBench", language);
            mkdirRecurse(directory);
            write(buildPath(directory, baseName(path,".psi") ~ "." ~ extensions[language]), value ~ "\n");
        }
        return value;
    }

    private void draw(string expression, size_t dimensions) {
        import std.process : pipeProcess, Redirect, wait;
        import std.file : write;
        // Neither source identifiers nor the output path enter the plot script.
        // The subprocess reads only generated x/y expressions and numeric bounds.
        checkRange();
        enforce(dimensions == 1 || dimensions == 2, "plot requires one or two scalar variables");
        auto script = (plotFile.length ? "set terminal postscript eps; " : "") ~
            "unset key; set samples 500; " ~ (dimensions == 1 ? "plot " : "splot " ~ plotRange ~ " ") ~
            plotRange ~ " " ~ expression;
        string[] command = ["gnuplot"];
        if (!plotFile.length) command ~= "-persist";
        command ~= ["-e", script];
        auto process = pipeProcess(command, Redirect.stdout);
        ubyte[] output;
        foreach (block; process.stdout.byChunk(16384)) output ~= block;
        enforce(wait(process.pid) == 0, "gnuplot failed");
        if (plotFile.length) write(plotFile, output);
    }
}

// Walk the typed scalar and binding IR. Never pass residual QSym syntax to
// another language or reinterpret an integral or a partial term as a number.
private struct Printer {
    string target;
    Arena arena;
    FunctionSyntax syntax;
    Bindings bindings;
    string[string] aliases;
    string axis;
    bool plotting;
    string[] names;
    bool atoms, continuous;
    size_t remaining = 8192;

    string render(ref FunctionResult result) {
        auto value = result.scalarOnly || result.lowered
            ? scalar(result.scalar.output,0) : bound(result.reduction.output,[],0);
        enforce(!(atoms && continuous), "a mixed measure has no single PDF or PMF");
        return value;
    }

    private Exception unsupported(string what) {
        return new Exception("--" ~ target ~ " cannot represent " ~ what);
    }

    private string symbol(string name) {
        import std.ascii : isAlpha, isDigit;
        foreach (i, other; names)
            if (name == other) return plotting ? (i ? "y" : "x") : name;
        names ~= name;
        if (plotting) return names.length == 1 ? "x" : "y";
        // Source variables may contain subscripts, primes or non-ASCII
        // letters. Reject names with no portable spelling, never drop them.
        enforce(name.length && isAlpha(name[0]), "invalid " ~ target ~ " variable: " ~ name);
        foreach (c; name) {
            if (isAlpha(c) || isDigit(c) || (c == '_' && target != "mathematica")) continue;
            throw unsupported("variable " ~ name);
        }
        import std.string : toLower;
        if ((target == "lisp" && ["nil","t","pi"].canFind(toLower(name))) ||
            (target == "python" && name == "math") || (target == "sympy" && name == "sympy") ||
            (["gnuplot","matlab"].canFind(target) && name == "pi") ||
            (["mathematica","maple"].canFind(target) && name == "Pi"))
            throw unsupported("reserved variable " ~ name);
        return name;
    }

    private string conditional(string test, string yes, string no) {
        switch (target) {
            case "python": return "(" ~ yes ~ " if " ~ test ~ " else " ~ no ~ ")";
            case "sympy": return "sympy.Piecewise((" ~ yes ~ "," ~ test ~ "),(" ~ no ~ ",True))";
            case "gnuplot": return "(" ~ test ~ " ? " ~ yes ~ " : " ~ no ~ ")";
            case "maple": return "piecewise(" ~ test ~ "," ~ yes ~ "," ~ no ~ ")";
            case "mathematica": return "If[" ~ test ~ "," ~ yes ~ "," ~ no ~ "]";
            case "lisp": return "(if " ~ test ~ " " ~ yes ~ " " ~ no ~ ")";
            // Thunks keep an inactive reciprocal or logarithm unevaluated.
            case "matlab": return "feval(subsref({@() " ~ no ~ ",@() " ~ yes ~
                "},substruct('{}',{1+double(" ~ test ~ ")})))";
            default: throw unsupported("a conditional");
        }
    }

    private string binary(string op, string x, string y) {
        if (target == "lisp") {
            if (op == "^") op = "expt";
            return "(" ~ op ~ " " ~ x ~ " " ~ y ~ ")";
        }
        if (target == "sympy") {
            if (op == "=") return "sympy.Eq(" ~ x ~ "," ~ y ~ ")";
            if (op == "and" || op == "or") return (op == "and" ? "sympy.And(" : "sympy.Or(") ~ x ~ "," ~ y ~ ")";
        }
        if (op == "=" && target != "maple") op = "==";
        if (op == "and" || op == "or") {
            if (target == "python" || target == "maple") op = " " ~ op ~ " ";
            else op = op == "and" ? "&&" : "||";
        }
        if (op == "^" && ["gnuplot","python","sympy"].canFind(target)) op = "**";
        if (target == "matlab" && ["*","/","^"].canFind(op)) op = "." ~ op;
        return "(" ~ x ~ op ~ y ~ ")";
    }

    private string negate(string x) {
        switch (target) {
            case "lisp", "python", "maple": return "(not " ~ x ~ ")";
            case "sympy": return "sympy.Not(" ~ x ~ ")";
            case "matlab": return "(~" ~ x ~ ")";
            default: return "(!" ~ x ~ ")";
        }
    }

    private string call(string name, string x, string y = null) {
        import std.ascii : toUpper;
        auto args = x ~ (y.length ? "," ~ y : "");
        bool inverse = ["acos","asin","atan"].canFind(name);
        switch (target) {
            case "python":
                if (name == "min" || name == "max")
                    return conditional(binary(name == "min" ? "<=" : ">=",x,y),x,y);
                name = "math." ~ (name == "abs" ? "fabs" : name);
                break;
            case "sympy", "mathematica":
                if (target == "mathematica" || ["abs","min","max"].canFind(name))
                    name = toUpper(name[0]) ~ name[1..$];
                if (target == "mathematica") {
                    if (inverse) name = "Arc" ~ name[1..$];
                    if (name == "Ceil") name = "Ceiling";
                    return name ~ "[" ~ args ~ "]";
                }
                name = "sympy." ~ (name == "ceil" ? "ceiling" : name);
                break;
            case "maple":
                if (inverse) name = "arc" ~ name[1..$];
                if (name == "gamma") name = "GAMMA";
                break;
            case "gnuplot":
                if (name == "min" || name == "max")
                    return conditional(binary(name == "min" ? "<=" : ">=",x,y),x,y);
                break;
            case "lisp":
                if (["erf","erfc","gamma"].canFind(name)) throw unsupported(name);
                if (name == "ceil") name = "ceiling";
                return "(" ~ name ~ " " ~ x ~ (y.length ? " " ~ y : "") ~ ")";
            default: break;
        }
        return name ~ "(" ~ args ~ ")";
    }

    private string number(Rational r) {
        if (r.integral) return r < Rational(0) && target != "lisp" ? "(" ~ r.toString ~ ")" : r.toString;
        auto numerator = to!string(r.numerator), denominator = to!string(r.denominator);
        if (target == "sympy") return "sympy.Rational(" ~ numerator ~ "," ~ denominator ~ ")";
        if (target == "gnuplot") numerator ~= ".0";
        return binary("/",numerator,denominator);
    }

    private string boolean(bool value) {
        switch (target) {
            case "lisp": return value ? "t" : "nil";
            case "python", "mathematica": return value ? "True" : "False";
            case "sympy": return value ? "sympy.true" : "sympy.false";
            case "gnuplot": return value ? "1" : "0";
            default: return value ? "true" : "false";
        }
    }

    private string operation(Node n, string x, string y) {
        if (n.sort == Sort.complex || n.sort == Sort.measure || n.sort == Sort.density)
            throw unsupported(to!string(n.sort) ~ " values");
        auto op = n.op;
        if (op == Op.builtin) {
            auto f = cast(Builtin)n.value;
            switch (f) with (Builtin) {
                case castNZ, castZQ, castQR: return x;
                case addN, addZ, addQ: op = Op.add; break;
                case mulN, mulZ, mulQ: op = Op.mul; break;
                case leN, leZ, leQ: op = Op.le; break;
                case ltN, ltZ, ltQ: op = Op.lt; break;
                case nonzeroN, nonzeroZ, nonzeroQ: op = Op.nonzero; break;
                case invQ: op = Op.inv; break;
                case floorN: return call("max","0",call("floor",x));
                case divN: return target == "python" ? binary("//",x,y) : call("floor",binary("/",x,y));
                case eqB: return target == "lisp" ? "(eq " ~ x ~ " " ~ y ~ ")" : binary("=",x,y);
                case powNN, powZN, powQN, powRN, powQZ, powRZ, powerR: return binary("^",x,y);
                case pi:
                    switch (target) {
                        case "python": return "math.pi";
                        case "sympy": return "sympy.pi";
                        case "mathematica", "maple": return "Pi";
                        default: return "pi";
                    }
                case e: return call("exp","1");
                case gammaR: return call("gamma",x);
                case sqrtR, expR, logR, sinR, cosR, tanR, sinhR, coshR, tanhR,
                     asinR, acosR, atanR, minR, maxR, floorR, ceilR, erfR, erfcR:
                    return call(builtinInfo(f).name,x,y);
                default: throw unsupported(builtinInfo(f).name);
            }
        }
        switch (op) {
            case Op.boolLit: return boolean(n.value != 0);
            case Op.variable:
                auto name = syntax.scalar.variables[n.value].name;
                return symbol(aliases.get(name,name));
            case Op.realLit, Op.numberLit: return number(arena.number(n).re);
            case Op.add: return binary("+",x,y);
            case Op.mul: return binary("*",x,y);
            case Op.inv: return binary("/",target == "gnuplot" ? "1.0" : target == "sympy" ? "sympy.S.One" : "1",x);
            case Op.nonzero: return negate(binary("=",x,"0"));
            case Op.pow: return binary("^",x,to!string(n.value));
            case Op.abs: return call("abs",x);
            case Op.lt: return binary("<",x,y);
            case Op.le: return binary("<=",x,y);
            case Op.not_: return negate(x);
            case Op.and_: return binary("and",x,y);
            case Op.or_: return binary("or",x,y);
            case Op.mask: return conditional(x,y,"0");
            default: throw unsupported(to!string(op));
        }
    }

    private void budget(uint depth) {
        enforce(depth < 128 && remaining, "external expression exceeds formatting budget");
        --remaining;
    }

    private string scalar(Term term, uint depth) {
        budget(depth);
        auto n = arena.view(term);
        return operation(n, n.arity > 0 ? scalar(arena.at(n.a),depth+1) : null,
                            n.arity > 1 ? scalar(arena.at(n.b),depth+1) : null);
    }

    private string bound(BoundTerm term, string[] locals, uint depth) {
        budget(depth);
        auto b = bindings;
        auto n = b.node(term);
        string child(uint id) { return bound(b.at(id),locals,depth+1); }
        auto ty = syntax.pool.view(b.type(term));
        if (ty.kind == TypeKind.distribution) {
            auto kind = syntax.pool.view(ty.fields[0]).kind;
            enforce(kind >= TypeKind.boolean && kind <= TypeKind.real_,
                    "external output requires a univariate scalar law");
        }
        switch (n.op) {
            case BoundOp.scalar: return scalar(arena.at(n.data),depth+1);
            case BoundOp.variable: return locals[n.data];
            case BoundOp.primitive:
                auto q = arena.view(arena.at(n.data));
                return operation(q,q.arity > 0 ? child(n.a) : null,q.arity > 1 ? child(n.b) : null);
            case BoundOp.equal: return binary("=",child(n.a),child(n.b));
            case BoundOp.conditional: return conditional(child(n.a),child(n.b),child(n.c));
            case BoundOp.distributionZero: return "0";
            case BoundOp.distributionAdd: return binary("+",child(n.a),child(n.b));
            case BoundOp.distributionScale: return binary("*",child(n.a),child(n.b));
            case BoundOp.distributionDirac:
                atoms = true;
                auto point = child(n.a);
                if (syntax.pool.view(b.type(b.at(n.a))).kind == TypeKind.boolean)
                    point = point == boolean(true) ? "1" : point == boolean(false) ? "0" :
                        conditional(point,"1","0");
                // A numeric equality test would miss isolated atoms when
                // sampled on a plot grid. Plot their CDF instead.
                auto test = binary(plotting ? "<=" : "=",point,symbol(axis));
                return conditional(test,"1","0");
            case BoundOp.distributionWeight:
                auto functionNode = b.node(b.at(n.a));
                if (functionNode.op != BoundOp.lambda || b.node(b.at(n.b)).op != BoundOp.distributionLebesgue)
                    throw unsupported("a residual weighted measure");
                continuous = true;
                return bound(b.at(functionNode.a),[symbol(axis)] ~ locals,depth+1);
            default: throw unsupported(to!string(n.op));
        }
    }
}
