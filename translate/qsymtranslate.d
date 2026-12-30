module qsymtranslate;

import ast.declaration;
import ast.expression;
import ast.semantic_ : isPreludeSymbol;
import ast.type;
import qsymshape : groupedRow, VectorFill, vectorFill, typeCallback;
import qsymarrays : QArrays;
import qsymdata : QData;
import qsymvectors : QVectors;
import qsymunions : QUnions;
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
    mixin QExpressions!();
    mixin QQueries!();
    mixin QInfer!();
    mixin QRank!();
    mixin QArrays!();
    mixin QData!();
    mixin QVectors!();
    mixin QUnions!();
    mixin QTensorLiterals!();
    mixin QRecords!();
    mixin QRecursiveRecords!();
    mixin QStatements!();
    mixin QOutcomes!();

    private bool tagged;
    VectorFill fill;
    @property bool hasOutcomeMarkers() const { return tagged; }
    private string answerType;
    private FunctionDef inspected;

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
            if (auto value = splitValue(id.meaning, env)) return value;
        }
        if (auto len = cast(FieldExp)e)
            if (!len.f.meaning && len.f.name == "length" && rowType(len.e.type))
                if (auto value = trivial(len.e, env)) return arrayLength(value);
        if (auto b = cast(ABinaryExp)e) {
            string op;
            if (cast(AddExp)b) op = "+";
            else if (cast(MulExp)b) op = "*";
            else if (cast(PowExp)b) op = "^";
            else if (cast(IDivExp)b && isSubtype(b.e1.type,ℕt()) && isSubtype(b.e2.type,ℕt()))
                return "divN(" ~ dimension(b.e1, env) ~ "," ~ dimension(b.e2, env) ~ ")";
            if (op) return "(" ~ dimension(b.e1, env) ~ op ~ dimension(b.e2, env) ~ ")";
        }
        throw new Exception(text("unsupported vector length ", e, " at ", e.loc));
    }

    string typeName(Expression ty, Env env) {
        if (!ty) throw new Exception("missing PSI type");
        if (cast(UnionTy)ty || openedVector(ty)) return typeName(unionStorage(ty),env);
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
            foreach (field; tuple.types) fields ~= typeName(fieldStorage(field,env),env);
            if (fields.length == 1) return "(" ~ fields[0] ~ ")^1";
            return packType(fields);
        }
        if (auto arrow = cast(FunTy)ty) {
            auto domain = typeName(fieldStorage(arrow.dom, env), env);
            // A returned dimension abstraction keeps its size argument. A
            // consumer of that size takes the length and lookup together,
            // so the closure type does not mention a caller-local binder.
            if (auto consumer = cast(FunTy)arrow.cod)
                if (arrow.isSquare && runtimeRow(consumer.dom, env) &&
                    !consumer.cod.hasAnyFreeVar(arrow.names))
                    return "(" ~ domain ~ "→" ~ kernelType(typeName(consumer, env)) ~ ")";
            if (arrow.cod.hasAnyFreeVar(arrow.names) && unionStorage(arrow.cod).hasAnyFreeVar(arrow.names)) {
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
            return "(" ~ typeName(fieldStorage(vec.next,env),env) ~ ")^(" ~ dimension(vec.num, env) ~ ")";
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

    // F[m](x)[n](y) has two different lexical environments. Keep the
    // prefix as a source closure until the nested abstraction receives its
    // dimensions. Each runtime argument is still evaluated exactly once.
    private string curriedClosure(Expression e, Env env, string delegate(GenericClosure) use) {
        auto base = sourceClosure(e, env);
        if (base.function_) return use(base);
        auto app = cast(CallExp)e;
        if (!app || hasReceiverCall(app)) return null;
        return curriedClosure(app.e, env, (GenericClosure closure) {
            auto fd = closure.function_;
            if (fd.isSquare != app.isSquare || !fd.body_ || fd.body_.s.length != 1) return null;
            auto ret = cast(ReturnExp)fd.body_.s[0];
            auto lambda = ret ? cast(LambdaExp)ret.e : null;
            if (!lambda) return null;
            Env captured;
            if (fd.isSquare) {
                string[] args;
                if (instantiate(app, closure, env, captured, args)) return use(GenericClosure(lambda.fd, captured));
                foreach (p; fd.params) if (isNumericTy(p.vtype) != NumericType.ℕt) return null;
            }
            auto args = [app.arg];
            if (fd.isTuple) {
                auto tuple = cast(TupleExp)app.arg;
                if (!tuple) return null;
                args = tuple.e;
            }
            if (fd.params.length != args.length) return null;
            auto domain = (cast(FunTy)app.e.type).dom;
            auto fields = fd.isTuple ? tupleFields(domain, env) : null;
            if (fd.isTuple && (!fields || fields.length != args.length)) return null;
            captured = closure.captured.dup;
            string argument(size_t i) {
                if (i == args.length) return use(GenericClosure(lambda.fd, captured));
                auto param = fd.params[i];
                // Dimensions in the domain have already been substituted by
                // the checker. Resolve the actual in the caller's scope.
                auto type = fd.isTuple ? fields[i] : domain;
                bool row = cast(VectorTy)param.vtype && rowArgument(args[i], env);
                if (row) type = vectorStorage(type);
                string capture(string value) {
                    captured[param] = row ? rememberVector(value) : value;
                    openPackage(captured[param], param.witnesses, param.opened, captured);
                    auto body = argument(i+1);
                    enforce(body.length, text("unsupported curried application at ", e.loc));
                    return body;
                }
                // Bind literal fields in order and capture the resulting
                // product directly in the environment of the inner lambda.
                if (auto tuple = cast(TupleExp)args[i])
                    if (auto items = tupleFields(type, env))
                        if (items.length == tuple.e.length)
                            return bindProduct(tuple.e, type, items, env, &capture);
                return bindAs(args[i], type, env, &capture);
            }
            return argument(0);
        });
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
        if (!arrow || !arrow.isSquare) return null;
        if (cast(CallExp)e)
            return curriedClosure(e, env, (GenericClosure closure) {
                auto handle = fresh();
                templates[handle] = closure;
                return use(handle, env);
            });
        if (!guard) return null;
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
    string specializedFunction(Expression e, Env env) {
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
        return functionValue(value.fd, concrete);
    }

    // A reference to an enclosing function denotes its fixed-point variable.
    // Expanding mutually recursive declarations builds nested fixed points in
    // lexical scope, so a closure can still refer to the outer approximation.
    string functionValue(FunctionDef fd, Env env, bool enter = false, bool entry = false) {
        import qsymshape : uniformTypeFamily;
        if (auto bound = fd in env) {
            if (auto closure = *bound in templates) {
                if (uniformTypeFamily(closure.function_))
                    return functionValue(closure.function_, closure.captured);
                throw new Exception(text("first-class type abstraction needs a concrete instantiation at ", fd.loc));
            }
            if (auto used = *bound in recursive) *used = true;
            if (auto calls = *bound in rankedCalls) calls.escaped = true;
            return *bound;
        }
        if (genericClosure(fd, env).function_ && !uniformTypeFamily(fd))
            throw new Exception(text("first-class type abstraction needs a concrete instantiation at ", fd.loc));
        if (!fd.body_) throw new Exception(text("no PSI body for ", fd.getName));
        auto inner = env.dup;
        auto self = fresh(), arg = fresh();
        recursive[self] = false;
        scope(exit) recursive.remove(self);
        inner[fd] = self;
        foreach (i, p; fd.params) {
            inner[p] = fd.isTuple && fd.params.length == 1 ? "get(" ~ arg ~ ",0)"
                                                          : argAt(arg, i, fd.params.length);
        }
        foreach (p; fd.params) openPackage(inner[p],p.witnesses,p.opened,inner);
        foreach (p; fd.params) inner[p] = fieldValue(inner[p], p.vtype, env);
        auto dom = typeName(fieldStorage(fd.ftype.dom, env), env);
        auto previousAnswer = answerType;
        scope(exit) answerType = previousAnswer;
        // A symbolic result length belongs to the value, just as for a
        // row returned to a dependent caller. Its type must be closed
        // once the entry's parameters go out of scope.
        bool row = entry && (runtimeRow(fd.ret,inner) || groupedRow(fd) || cast(ArrayTy)fill.output) && !openedVector(fd.ret);
        auto output = entry && fill.output ? fill.output : row ? vectorStorage(fd.ret) : fd.ret;
        answerType = typeName(output, inner);
        if (row) {
            sliceConsumers[fd] = SliceConsumer(self,null,null,false,true,new bool[fd.params.length],null);
            projectedFunctions[self] = fd;
        }
        scope(exit) if (row) { sliceConsumers.remove(fd); projectedFunctions.remove(self); }
        trackRankFields(fd,inner,self);
        scope(exit) rankedCalls.remove(self);
        // Keep the full decision process, with a Unit result. Only the
        // terminal branch can produce a sample. qsym solves the resulting
        // atomic fixed point, even when the terminal kernel is continuous.
        import qsymretry : retryTrial, Retry;
        auto trial = sourceStage ? Retry.init : retryTrial(fd);
        string body;
        if (trial.probability) {
            auto p = literalProbability(trial.probability), gate = fresh();
            auto no = trial.again ? "δ(())" : gate, yes = trial.again ? gate : "δ(())";
            auto choose = "(μ₀(" ~ gate ~ ":Distribution(Unit)).addD(scaleD(1-" ~ p ~ "," ~ no ~
                          "),scaleD(" ~ p ~ "," ~ yes ~ ")))";
            auto stop = trial.again ? functionBody(fd,inner,1,output) :
                block(trial.stop,enterBlock(fd.body_,inner),output,(Env after)=>reject(answerType));
            body = "bindD(" ~ choose ~ ",λ(" ~ fresh() ~ ":Unit)." ~ stop ~ ")";
        } else body = functionBody(fd, inner, 0, output);
        // A closed nullary entry is already a computation. Generating a lambda
        // and applying it to Unit would force Lean to substitute through the
        // entire reified program, including all its nested closures.
        if (enter && !recursive[self]) return body;
        auto kernel = "λ(" ~ arg ~ ":" ~ dom ~ ")." ~ body;
        if (entry && tagged && !sourceStage) {
            import qsymrankrows : rankRows;
            auto rows = rankRows(fd);
            if (rows.valid) return "(λ(" ~ arg ~ ":" ~ dom ~ ")." ~ rows.term(inner[fd.params[0]]) ~ ")";
        }
        if (recursive[self]) {
            if ((enter || fd is inspected) && !sourceStage && tagged) {
                import qsyminspection : inspection;
                import std.string : replace;
                if(auto term = inspection(fd,!enter).term) {
                    term=term.replace("@carrier@",answerType);
                    if(enter) return term;
                    foreach(i,p;fd.params) term=term.replace(text("@arg",i,"@"),inner[p]);
                    return "(λ(" ~ arg ~ ":" ~ dom ~ ")." ~ term ~ ")";
                }
            }
            if (row) return sourceFixed(self,kernel,answerType,dom);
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
        if(preferRowLoops) {
            fill=vectorFill(entry);
            // A packed constructor can be the whole row producer.
            // Give source export and fallback the same carrier decision
            // even if no recursive update follows the constructor.
            keptRowLoop=fill.output !is null;
        }
        import qsyminspection : inspectedHelper;
        inspected = inspectedHelper(entry);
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
            return scoped("massD(bindD(" ~ term ~ ",λ(" ~ fresh() ~ ":" ~ typeName(entry.ret, env) ~ ").zeroD(Unit)))");
        }
        if (successOnly && tagged) return scoped(successPart(term, typeName(entry.ret, env)));
        return scoped(term);
    }
}
