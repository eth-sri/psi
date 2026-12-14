module qsymtranslate;

import ast.declaration;
import ast.expression;
import ast.semantic_ : isPreludeSymbol;
import ast.type;
import qsymarrays : QArrays;
import qsymconvolution : QConvolution;
import qsymdata : QData;
import qsymvectors : QVectors;
import qsymtensorliteral : QTensorLiterals;
import qsymrecords : QRecords;
import qsymrecursive : QRecursiveRecords;
import qsymexpr : QExpressions;
import qsymqueries : QQueries;
import qsyminfer : QInfer;
import qsymrank : QRank;
import qsymoutcomes : QOutcomes, NeedOutcomes;
import qsymstatements : QStatements;
import std.array : join;
import std.conv : text;

alias Env = string[Declaration];

final class Translator {
    import qsympolynomial : QPolynomials;
    mixin QPolynomials!();
    mixin QConvolution!();
    import qsymtrials : QTrials;
    mixin QTrials!();
    import qsymindependent : QIndependentMoments;
    mixin QIndependentMoments!();
    mixin QExpressions!();
    mixin QQueries!();
    mixin QInfer!();
    mixin QRank!();
    mixin QArrays!();
    mixin QData!();
    mixin QVectors!();
    mixin QTensorLiterals!();
    mixin QRecords!();
    mixin QRecursiveRecords!();
    mixin QStatements!();
    mixin QOutcomes!();

    // A constant error projection can erase the entire kernel. Its source
    // still has to satisfy qsym's typing and fixed-point admissibility checks.
    string erasedKernel;
    // Emit the structural kernel when proving the correspondence to the
    // independently embedded source. Never replace it with a derived law.
    bool structural;
    private bool tagged;
    @property bool hasOutcomeMarkers() const { return tagged; }
    private string answerType;

    private size_t serial;
    private bool[string] recursive;

    private struct GenericClosure {
        FunctionDef function_;
        Env captured;
    }
    private GenericClosure[string] templates;
    private string[][FunctionDef] activeTypes;

    // Named real parameters have whole-program scope. Keep them distinct from
    // source locals and from the private pv binders, even across inlined calls.
    private string[string] holes, externalReals;

    // Outer real arguments of translate(), before the declared PSI parameters.
    string[] realParameters() {
        import std.algorithm : sort;
        return holes.keys.sort.release() ~ externalReals.keys.sort.release();
    }

    private string literalParameter(string name) {
        import qsym.lexer : symbolCode;
        return externalReals[name] = "sym_" ~ symbolCode(name);
    }

    private string parameter(string sourceName) {
        import std.algorithm : all;
        import std.ascii : isAlphaNum;
        import std.digest : toHexString;
        if (auto known = sourceName in holes) return *known;
        auto name = sourceName.all!(c => c < 128 && isAlphaNum(c))
                  ? "hole_" ~ sourceName : "hole_u_" ~ (cast(const(ubyte)[])sourceName).toHexString;
        return holes[sourceName] = name;
    }

    string fresh() { return text("pv", serial++); }

    static string pack(string[] xs) {
        if (xs.length == 1) return xs[0];
        return "(" ~ xs.join(",") ~ ")";
    }

    static string packType(string[] xs) {
        if (!xs.length) return "Unit";
        if (xs.length == 1) return xs[0];
        return "(" ~ xs.join("×") ~ ")";
    }

    static string argAt(string arg, size_t i, size_t count) {
        return count == 1 ? arg : text("get(", arg, ",", i, ")");
    }

    private size_t[string] naturalArguments;

    // Only a literal or an already specialized parameter is erased here.
    // An arbitrary expression for a dimension still runs in source order.
    private bool staticNatural(Expression e, Env env, out size_t value) {
        import std.conv : to;
        if (auto n = e.asIntegerConstant()) {
            if (n.get() < 0 || n.get() > size_t.max) return false;
            value = n.get().to!size_t;
            return true;
        }
        if (auto id = cast(Identifier)e) {
            auto bound = splitValue(id.meaning, env);
            if (auto n = bound in naturalArguments) {
                value = *n;
                return true;
            }
            // The source checker exposes a top-level initializer only after
            // its declaration is final. Local runtime bindings retain priority.
            if (!bound) if (auto init = id.getInitializer())
                if (cast(LiteralExp)init) return staticNatural(init, env, value);
        }
        return false;
    }

    private ITupleTy tupleFields(Expression type, Env env) {
        if (auto fields = type.isTupleTy) return fields;
        auto vec = cast(VectorTy)type;
        size_t length;
        if (vec && staticNatural(vec.num, env, length))
            return vectorTy(vec.next, LiteralExp.makeInteger(length)).isTupleTy;
        return null;
    }

    private string dimension(Expression e, Env env) {
        size_t size;
        if (staticNatural(e, env, size)) return text(size);
        if (auto n = e.asIntegerConstant(true)) return text(n.get());
        if (auto id = cast(Identifier)e) {
            if (auto value = id.meaning in env) return *value;
        }
        if (auto b = cast(ABinaryExp)e) {
            string op;
            if (cast(AddExp)b) op = "+";
            else if (cast(MulExp)b) op = "*";
            else if (cast(PowExp)b) op = "^";
            if (op) return "(" ~ dimension(b.e1, env) ~ op ~ dimension(b.e2, env) ~ ")";
        }
        throw new Exception(text("unsupported vector length ", e, " at ", e.loc));
    }

    string typeName(Expression ty, Env env) {
        if (!ty) throw new Exception("missing PSI type");
        if (cast(BottomTy)ty) return "Empty";
        if (auto record = recordOf(ty)) return recordType(record, recordEnv(ty, env));
        switch (isNumericTy(ty)) {
            case NumericType.Bool: return "𝔹";
            case NumericType.ℕt: return "ℕ";
            case NumericType.ℤt: return "ℤ";
            case NumericType.ℚt: return "ℚ";
            case NumericType.ℝ: return "ℝ";
            case NumericType.ℂ: return "ℂ";
            default: break;
        }
        if (auto tuple = cast(TupleTy)ty) {
            string[] fields;
            foreach (field; tuple.types) fields ~= typeName(field, env);
            if (fields.length == 1) return "(" ~ fields[0] ~ ")^1";
            return packType(fields);
        }
        if (auto arrow = cast(FunTy)ty) {
            auto domain = typeName(arrow.dom, env);
            if (arrow.cod.hasAnyFreeVar(arrow.names)) {
                if (arrow.params.length != 1 || domain != "ℕ")
                    throw new Exception(text("qsym dependent function types require a single natural parameter at ", ty.loc));
                auto captured = env.dup;
                auto arg = fresh();
                captured[arrow.params[0]] = arg;
                return "(Π(" ~ arg ~ ":ℕ)." ~ kernelType(typeName(arrow.cod, captured)) ~ ")";
            }
            return "(" ~ domain ~ "→" ~ kernelType(typeName(arrow.cod, env)) ~ ")";
        }
        if (cast(TypeTy)ty) return "Type";
        if (cast(StringTy)ty) return arrayType("ℕ");
        if (auto arr = cast(ArrayTy)ty) return arrayType(typeName(arr.next, env));
        if (auto vec = cast(VectorTy)ty)
            return "(" ~ typeName(vec.next, env) ~ ")^(" ~ dimension(vec.num, env) ~ ")";
        if (auto id = cast(Identifier)ty) {
            if (auto bound = id.meaning in env) return *bound;
            if (auto init = id.getInitializer()) if (init !is ty) return typeName(init, env);
        }
        if (auto call = cast(CallExp)ty) {
            if (auto id = cast(Identifier)call.e)
                if (isPreludeSymbol(id) == "Distribution")
                    return kernelType(typeName(call.arg, env));
        }
        throw new Exception(text("unsupported PSI type ", ty, " at ", ty.loc));
    }

    // Keep a lexical type abstraction in the source environment until its
    // actual type arguments are known. Its handle is never a qsym term.
    private GenericClosure sourceClosure(Expression e, Env env) {
        if (auto ann = cast(TypeAnnotationExp)e) return sourceClosure(ann.e, env);
        FunctionDef fn = cast(FunctionDef)e;
        if (auto lam = cast(LambdaExp)e) fn = lam.fd;
        if (auto id = cast(Identifier)e) {
            for (auto decl = id.meaning; decl; decl = decl.splitFrom) {
                if (auto bound = decl in env) {
                    if (auto captured = *bound in templates) return *captured;
                    return GenericClosure.init;
                }
            }
            fn = cast(FunctionDef)id.meaning;
        }
        if (!fn) return GenericClosure.init;
        return GenericClosure(fn, env);
    }

    private GenericClosure genericClosure(Expression e, Env env) {
        auto closure = sourceClosure(e, env);
        auto fn = closure.function_;
        if (!fn || !fn.isSquare) return GenericClosure.init;
        foreach (param; fn.params) if (!cast(TypeTy)param.vtype) return GenericClosure.init;
        return closure;
    }

    private string captureGeneric(Expression e, Env env) {
        if (auto id = cast(Identifier)e) {
            auto bound = splitValue(id.meaning, env);
            if (bound in templates) return bound;
        }
        auto closure = genericClosure(e, env);
        if (!closure.function_) {
            closure = sourceClosure(e, env);
            if (!closure.function_ || !hasTypeCallback(closure.function_)) return null;
        }
        auto handle = fresh();
        templates[handle] = closure;
        return handle;
    }

    private static bool typeCallback(Expression type) {
        auto fn = cast(FunTy)type;
        if (!fn || !fn.isSquare) return false;
        foreach (param; fn.params) if (!cast(TypeTy)param.vtype) return false;
        return true;
    }

    private static bool hasTypeCallback(FunctionDef fd) {
        if (!fd.isSquare) foreach (param; fd.params) if (typeCallback(param.vtype)) return true;
        return false;
    }

    private struct CallbackInstance {
        string self;
        string[] handles;
    }
    private CallbackInstance[FunctionDef] callbackInstances;

    // Static specialization erases polymorphic parameters. Runtime arguments
    // still enter a qsym function and keep their call-by-value order. A recursive
    // call receiving the same closure handles reuses that function's fixed point.
    private string callbackApplication(CallExp call, Env env) {
        if (call.isSquare) return null;
        auto closure = sourceClosure(call.e, env);
        auto fd = closure.function_;
        if (!fd || !hasTypeCallback(fd)) return null;
        Expression[] args;
        if (fd.isTuple) {
            auto tuple = cast(TupleExp)call.arg;
            if (!tuple) return null;
            args = tuple.e;
        } else args = [call.arg];
        if (args.length != fd.params.length) return null;
        auto parameters = closure.captured.dup;
        string[] handles, values, types;
        auto argument = fresh();
        auto runtimeCount = fd.params.length;
        foreach (p; fd.params) if (typeCallback(p.vtype)) --runtimeCount;
        string lower(size_t i, Env entry) {
            if (i < args.length) {
                auto parameter = fd.params[i];
                if (typeCallback(parameter.vtype)) {
                    return selectGeneric(args[i], entry, (string handle, Env after) {
                        auto old = handles;
                        handles ~= handle;
                        scope(exit) handles = old;
                        parameters[parameter] = handle;
                        return lower(i + 1, after);
                    });
                }
                return bindAs(args[i], parameter.vtype, entry, (string v) {
                    auto oldValues = values, oldTypes = types;
                    scope(exit) { values = oldValues; types = oldTypes; }
                    parameters[parameter] = argAt(argument, values.length, runtimeCount);
                    types ~= typeName(parameter.vtype, parameters);
                    values ~= v;
                    return lower(i + 1, entry);
                });
            }
            if (auto active = fd in callbackInstances) {
                enforce(active.handles == handles && splitValue(fd, closure.captured) == active.self,
                    "recursive higher-rank call changes its lexical closure or polymorphic arguments at " ~ call.loc.toString());
                recursive[active.self] = true;
                return active.self ~ "(" ~ pack(values) ~ ")";
            }
            auto self = fresh();
            auto handle = fresh();
            // The closure environment records which dynamic invocation a self-reference belongs to.
            auto captured = closure.captured.dup;
            captured[fd] = self;
            templates[handle] = GenericClosure(fd, captured);
            parameters[fd] = handle;
            callbackInstances[fd] = CallbackInstance(self, handles.dup);
            recursive[self] = false;
            scope(exit) { callbackInstances.remove(fd); recursive.remove(self); }
            auto old = answerType;
            answerType = typeName(fd.ret, parameters);
            scope(exit) answerType = old;
            auto body = functionBody(fd, parameters);
            auto dom = packType(types);
            auto fun = "λ(" ~ argument ~ ":" ~ dom ~ ")." ~ body;
            if (recursive[self]) fun = sourceFixed(self, fun, answerType, dom);
            return "(" ~ fun ~ ")(" ~ pack(values) ~ ")";
        }
        return lower(0, env);
    }

    // A branch can choose a polymorphic closure before any type application is
    // known. Translate its consumer under each lexical binding. The condition
    // and preceding branch statements still run once, even for multiple uses.
    private string selectGeneric(Expression e, Env env, ValueState use) {
        if (auto handle = captureGeneric(e, env)) return use(handle, env);
        if (auto annotation = cast(TypeAnnotationExp)e) return selectGeneric(annotation.e, env, use);
        auto guard = cast(IteExp)e;
        auto arrow = cast(FunTy)e.type;
        if (!guard || !arrow || !arrow.isSquare) return null;
        string arm(CompoundExp block, Env entry) {
            enforce(block && block.s.length, "empty branch in a polymorphic PSI expression");
            return statements(block.s[0..$-1], enterBlock(block, entry), stateAnswer, (Env local) {
                auto code = selectGeneric(block.s[$-1], local, (string handle, Env finalEnv) =>
                    use(handle, leaveBlock(block, entry, finalEnv)));
                enforce(code.length, "a polymorphic choice needs a resolved closure at " ~ block.loc.toString());
                return code;
            });
        }
        return stateValue(guard.cond, env, (string test, Env after) =>
            "(if " ~ test ~ " then " ~ arm(guard.then, after) ~ " else " ~ arm(guard.othw, after) ~ ")");
    }

    private bool instantiate(CallExp call, GenericClosure closure, Env env, out Env concrete, out string[] arguments) {
        auto outer = closure.function_;
        Expression[] args;
        if (outer.isTuple) {
            auto tuple = cast(TupleExp)call.arg;
            if (!tuple) return false;
            args = tuple.e;
        } else args = [call.arg];
        if (args.length != outer.params.length) return false;
        concrete = closure.captured.dup;
        foreach (i, param; outer.params) {
            if (cast(TypeTy)param.vtype) concrete[param] = typeName(args[i], env);
            else {
                size_t size;
                if (isNumericTy(param.vtype) != NumericType.ℕt || !staticNatural(args[i], env, size)) return false;
                concrete[param] = text("(", size, ":ℕ)");
                naturalArguments[concrete[param]] = size;
            }
            arguments ~= concrete[param];
            if (param.name && param.name.meaning) concrete[param.name.meaning] = concrete[param];
        }
        return true;
    }

    private string[FunctionDef] activeTypeValues;
    private string[][FunctionDef] valueSignatures;

    // Square application may compute a value directly. Unlike the common
    // square-then-lambda case, this must retain assertions, draws and recursion.
    private string instantiatedBody(CallExp call, GenericClosure closure, Env env) {
        auto fd = closure.function_;
        Env concrete;
        string[] args;
        if (!instantiate(call, closure, env, concrete, args)) return null;
        // A recursive reference denotes this same type instantiation and closure.
        // A new receiver or lexical capture must not reuse an unrelated approximation.
        auto signature = args.dup;
        if (fd.context) signature ~= splitValue(fd.context, closure.captured);
        foreach (decl; fd.capturedDecls) signature ~= splitValue(decl, closure.captured);
        if (auto bound = fd in activeTypeValues) {
            enforce(valueSignatures[fd] == signature, "recursive type application changes arguments or captures of " ~ fd.getName);
            recursive[*bound] = true;
            return *bound;
        }
        auto self = fresh();
        activeTypeValues[fd] = self;
        valueSignatures[fd] = signature;
        recursive[self] = false;
        scope(exit) { activeTypeValues.remove(fd); valueSignatures.remove(fd); recursive.remove(self); }
        auto saved = answerType;
        answerType = typeName(fd.ret, concrete);
        scope(exit) answerType = saved;
        auto body = functionBody(fd, concrete);
        return recursive[self] ? sourceFixed(self, body, answerType) : body;
    }

    private string appliedTemplate(CallExp call, Env env) {
        if (!call.isSquare) return null;
        if (auto field = cast(FieldExp)call.e) {
            auto method = cast(FunctionDef)field.f.meaning;
            if (!method || !method.isSquare || !method.context || !recordOf(field.e.type)) return null;
            return bindValue(field.e, env, (string receiver) {
                auto capture = openRecord(recordOf(field.e.type), receiver, recordEnv(field.e.type, env));
                capture[method.context] = receiver;
                if (method.contextVal) capture[method.contextVal] = receiver;
                return instantiatedBody(call, GenericClosure(method, capture), env);
            });
        }
        auto closure = genericClosure(call.e, env);
        return closure.function_ ? instantiatedBody(call, closure, env) : null;
    }

    // Instantiate a type abstraction at its source application. Its resolved
    // value lambda can then use concrete type annotations in qsym. A reference
    // back to the same instantiation reuses that lambda's fixed point.
    string specializedFunction(Expression e, Env env, GenericClosure source = GenericClosure.init) {
        auto call = cast(CallExp)e;
        if (!call || !call.isSquare) return null;
        auto closure = sourceClosure(call.e, env);
        auto outer = closure.function_;
        if (!outer || !outer.isSquare || !outer.body_ || outer.body_.s.length != 1)
            return null;
        auto ret = cast(ReturnExp)outer.body_.s[0];
        if (!ret) return null;
        auto value = cast(LambdaExp)ret.e;
        if (!value) return null;
        Env concrete;
        string[] arguments;
        if (!instantiate(call, closure, env, concrete, arguments)) return null;
        if (auto active = value.fd in activeTypes) {
            if (*active != arguments && !genericClosure(call.e, env).function_) return null;
            if (*active != arguments)
                throw new Exception(text("recursive call changes the instantiation of ", outer.getName));
            if (auto bound = value.fd in env) concrete[value.fd] = *bound;
            return functionValue(value.fd, concrete);
        }
        activeTypes[value.fd] = arguments;
        scope(exit) activeTypes.remove(value.fd);
        return functionValue(value.fd, concrete, false, false, source);
    }

    // A state-preserving retry draws the terminal kernel as a first-class value, then
    // samples it once. RetrySampling.stages justifies this ordering for every
    // unfolding, including when the terminal is a partial continuous chart.
    private string sampledRetry(FunctionDef fd, Env env, string self, Expression resultAs = null,
                                bool delegate(Expression, Env) sameFunction = null) {
        import ast.semantic_ : isPreludeCall;
        if (updatingMethod || fd.isConstructor || sourceStage || hasScopeQuery(fd)) return null;
        auto body = fd.body_.s;
        if (!body.length) return null;
        auto guard = cast(IteExp)unscopedStatement(body[0]);
        if (!guard || !guard.then) return null;
        auto coin = cast(CallExp)rankArgument(guard.cond);
        if (!coin || isPreludeCall(coin) != "flip") return null;
        auto weights = coinWeights(coin.arg);
        if (!weights.interior) return null;
        struct Arm {
            Expression[] statements;
            Env entry;
        }
        auto entry = enterBlock(fd.body_,env);
        auto yes = Arm(guard.then.s,enterBlock(guard.then,entry));
        Arm no;
        if (guard.othw && guard.othw.s.length) {
            if (body.length != 1) return null;
            no = Arm(guard.othw.s,enterBlock(guard.othw,entry));
        } else {
            // The suffix uses the PSI checker's merged declarations after the
            // condition. The empty else branch carries their incoming values.
            if (body.length == 1) return null;
            auto after = guard.othw ? leaveBlock(guard.othw,entry,enterBlock(guard.othw,entry)) : entry;
            no = Arm(body[1..$],after);
        }
        bool again(Arm arm) {
            if (arm.statements.length != 1) return false;
            auto ret = cast(ReturnExp)unscopedStatement(arm.statements[0]);
            if (!ret) return false;
            auto call = cast(CallExp)rankArgument(ret.e);
            if (!call || call.isSquare) return false;
            if (sameFunction) {
                if (!sameFunction(call.e,arm.entry)) return false;
            } else {
                auto name = cast(Identifier)call.e;
                if (!name || !name.meaning || name.meaning.canonicalSource !is fd) return false;
            }
            Expression[] args;
            if (fd.isTuple) {
                auto tuple = cast(TupleExp)rankArgument(call.arg);
                if (!tuple) return false;
                args = tuple.e;
            } else args = [call.arg];
            if (args.length != fd.params.length) return false;
            foreach (index, param; fd.params) {
                auto id = cast(Identifier)rankArgument(args[index]);
                if (!id || !id.meaning || splitValue(id.meaning,arm.entry) != env[param]) return false;
            }
            return true;
        }
        bool repeatYes = again(yes);
        if (repeatYes == again(no)) return null;

        // A second use of the recursive function (including via a closure)
        // in the terminal computation belongs to the general function binder.
        auto saved = queryFrame;
        queryFrame = QueryFrame(fd, env);
        scope(exit) queryFrame = saved;
        auto terminal = repeatYes ? no : yes;
        bool fallsThrough;
        auto end = statements(terminal.statements, terminal.entry, resultAs ? resultAs : fd.ret, (Env unused) {
            fallsThrough = true;
            return reject(answerType);
        });
        if (recursive[self] || fallsThrough) return null;
        auto type = kernelType(answerType);
        auto previous = fresh(), result = fresh();
        auto success = "δ(" ~ end ~ ")";
        auto choice = "addD(scaleD(" ~ weights.no ~ "," ~ (repeatYes ? success : previous)
                    ~ "),scaleD(" ~ weights.yes ~ "," ~ (repeatYes ? previous : success) ~ "))";
        return "bindD(μ₀(" ~ previous ~ ":Distribution(" ~ type ~ "))." ~ choice ~
               ",λ(" ~ result ~ ":" ~ type ~ ")." ~ result ~ ")";
    }

    // A reference to an enclosing function denotes its fixed-point variable.
    // Expanding mutually recursive declarations builds nested fixed points in
    // lexical scope, so a closure can still refer to the outer approximation.
    string functionValue(FunctionDef fd, Env env, bool enter = false, bool external = false,
                         GenericClosure source = GenericClosure.init, IntegerBound[] inputs = null) {
        if (auto bound = fd in env) {
            if (*bound in templates)
                throw new Exception(text("first-class type abstraction needs a concrete instantiation at ", fd.loc));
            if (auto used = *bound in recursive) *used = true;
            if (auto calls = *bound in rankedCalls) calls.escaped = true;
            return *bound;
        }
        if (genericClosure(fd, env).function_)
            throw new Exception(text("first-class type abstraction needs a concrete instantiation at ", fd.loc));
        if (!fd.body_) throw new Exception(text("no PSI body for ", fd.getName));
        if (!structural && enter && external && !sourceStage && !tagged) {
            if (auto trials = trialLaw(fd)) return trials;
            if (auto product = independentProduct(fd)) return product;
            if (auto moment = independentMoment(fd)) return moment;
            if (auto law = continuousReturnLaw(fd)) return law;
        }
        auto inner = env.dup;
        auto self = fresh(), arg = fresh();
        recursive[self] = false;
        scope(exit) recursive.remove(self);
        inner[fd] = self;
        foreach (i, p; fd.params) {
            inner[p] = fd.isTuple && fd.params.length == 1 ? "get(" ~ arg ~ ",0)"
                                                          : argAt(arg, i, fd.params.length);
        }
        foreach (i, bound; inputs) drawBounds[inner[fd.params[i]]] = bound;
        scope(exit) foreach (i; 0 .. inputs.length) drawBounds.remove(inner[fd.params[i]]);
        if (source.function_ && fd.params.length == 1 && !fd.isTuple)
            inferredSources[arg] = source;
        scope(exit) inferredSources.remove(arg);
        auto dom = typeName(fd.ftype.dom, env);
        auto previousAnswer = answerType;
        scope(exit) answerType = previousAnswer;
        answerType = typeName(fd.ret, inner);
        trackRankFields(fd,inner,self);
        scope(exit) rankedCalls.remove(self);
        if (!structural) if (auto distribution = sampledRetry(fd, inner, self))
            return enter ? distribution : "(λ(" ~ arg ~ ":" ~ dom ~ ")." ~ distribution ~ ")";
        auto body = external && fd.params.length ? fixedInputBody(fd, inner, self) : functionBody(fd, inner);
        // Recursive invocations may supply different arguments.
        if (recursive[self] && (inputs.length || arg in inferredSources)) {
            foreach (i; 0 .. inputs.length) drawBounds.remove(inner[fd.params[i]]);
            inferredSources.remove(arg);
            body = functionBody(fd, inner);
        }
        // A closed nullary entry is already a computation. Generating a lambda
        // and applying it to Unit would force Lean to substitute through the
        // entire reified program, including all its nested closures.
        if (enter && !recursive[self]) return body;
        auto kernel = "λ(" ~ arg ~ ":" ~ dom ~ ")." ~ body;
        if (recursive[self]) {
            string seedError;
            if (!structural && !sourceStage && finiteInspection(fd,inner,seedError)) {
                // The body reads its callback only through the certified
                // bit. One call with a witness gives the selected branch.
                auto seed = seedError=="0" ? reject(answerType) : fault(answerType);
                if(seedError!="0" && seedError!="1") seed="scaleD(("~seedError~":ℝ),"~seed~")";
                auto witness = "(λ(" ~ fresh() ~ ":" ~ dom ~ ")." ~ seed ~ ")";
                auto result = "(λ(" ~ self ~ ":" ~ typeName(fd.ftype,env) ~ ").(" ~ kernel ~ "))(" ~ witness ~ ")";
                return result ~ (enter ? "(())" : "");
            }
            if (auto calls = self in rankedCalls) if (!calls.escaped && (calls.possible.length || calls.pairs.length) && calls.nested)
                return rankedKernel(self, kernel, typeName(fd.ftype, env), answerType, dom, *calls, fd);
            return sourceFixed(self, kernel, answerType, dom, typeName(fd.ftype, env)) ~ (enter ? "(())" : "");
        }
        return "(" ~ kernel ~ ")";
    }

    string translate(FunctionDef entry, bool successOnly = false, bool errorOnly = false, bool stages = false) {
        if (entry.params.length && (successOnly || errorOnly))
            throw new Exception("outcome projection needs a nullary entry point");
        Env env;
        erasedKernel = null;
        tagged = false;
        pointPayload = null;
        templates = null;
        serial = 0;
        holes = null; externalReals = null;
        sourceStage = stages ? fresh() : null;
        string scoped(string value) {
            import std.algorithm : sort;
            auto symbols = externalReals.keys.sort;
            foreach_reverse (name; symbols) value = "(λ(" ~ externalReals[name] ~ ":ℝ)." ~ value ~ ")";
            auto names = holes.keys.sort;
            foreach_reverse (name; names) value = "(λ(" ~ holes[name] ~ ":ℝ)." ~ value ~ ")";
            return sourceStage ? "(λ(" ~ sourceStage ~ ":ℕ)." ~ value ~ ")" : value;
        }
        string term;
        try {
            term = functionValue(entry, env, entry.params.length == 0, true);
        } catch (NeedOutcomes _) {
            tagged = true;
            pointPayload = null;
            templates = null;
            serial = 0;
            holes = null; externalReals = null;
            sourceStage = stages ? fresh() : null;
            term = functionValue(entry, env, entry.params.length == 0, true);
        }
        if (entry.params.length) return scoped(term);
        if (errorOnly) {
            if (tagged) return scoped(errorMass(term, typeName(entry.ret, env)));
            erasedKernel = scoped(term);
            return scoped("(0:ℝ)");
        }
        if (successOnly && tagged) return scoped(successPart(term, typeName(entry.ret, env)));
        return scoped(term);
    }
}
