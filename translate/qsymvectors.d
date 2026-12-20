module qsymvectors;

// The source checker supplies the element function for a comprehension. Calling
// it once for each element preserves independence of its internal draws, while
// every call captures the same values from the surrounding program.
mixin template QVectors() {
    import ast.expression : CallExp, Expression, Identifier, TupleExp, VectorForExp;
    import ast.declaration : FunctionDef;
    import ast.semantic_ : isPreludeSymbol, typeForDecl;
    import ast.type : ArrayTy, VectorTy, arrayTy, ℕt;
    import std.conv : text;
    import std.exception : enforce;
    import util : ℤ, floormod;

    // A vector whose length becomes known at runtime can be eliminated into
    // an array or read at an index without constructing a qsym A^n. Store
    // the same canonical (length, lookup) used by PSI arrays. The constructor
    // evaluates length then initializer once, including when length is zero.
    private string[string] sizedVectors;

    private string sizedVector(Expression e, Env env, string delegate(string,Env) use) {
        import ast.expression : CompoundExp, IteExp, LetExp, TypeAnnotationExp, TypeAnnotationType, withoutIdentityAnnotations;
        e = withoutIdentityAnnotations(e);
        if (auto let = cast(LetExp)e)
            if (auto rhs = let.isForward(true)) return sizedVector(rhs, env, use);
        if (auto id = cast(Identifier)e) {
            if (auto stored = splitValue(id.meaning, env) in sizedVectors) return use(*stored, env);
        }

        auto call = cast(CallExp)e;
        auto vec = cast(VectorTy)e.type;
        if (!vec) return null;
        if (!fill.stores(e) && tupleFields(vec,env)) {
            // A fixed result type at the call site does not change the
            // producer's row representation. Retain that representation
            // across local bindings, just as at a row argument boundary.
            import qsymshape : compactRow;
            if (compactRow(e)) {
                if (auto comp = cast(VectorForExp)e) return arrayComprehension(comp,env,use);
                if (auto application = vectorApplication(call,env,use)) return application;
            }
            // Substitution may fix a concatenation's total length while its
            // producers still return a runtime row. Materialize only at the
            // consumer boundary, preserving left-to-right evaluation.
            import ast.expression : CatExp;
            auto cat = cast(CatExp)e;
            if (!cat || hasReceiverCall(cat) ||
                !(rowArgument(cat.e1,env) || rowArgument(cat.e2,env))) return null;
            auto storage = arrayTy(vec.next);
            auto previous = answerType, target = typeName(storage,env);
            string joined;
            {
                answerType = target;
                scope(exit) answerType = previous;
                joined = bindAs(cat.e1,storage,env,(string left) =>
                    bindAs(cat.e2,storage,env,(string right) =>
                        point(arrayConcat(arrayCoercion(left,storage,storage,env),
                            arrayCoercion(right,storage,storage,env),typeName(vec.next,env)))));
            }
            return sequence(joined,target,previous,(string row) => use(row,env));
        }
        // A cast refines the actual length, it never constructs extra
        // entries. Keep the operand's row until after checking its length.
        if (auto castTo = cast(TypeAnnotationExp)e)
            if (cast(VectorTy)castTo.e.type || cast(ArrayTy)castTo.e.type) {
                auto storage = arrayTy(vec.next);
                string checkedRow(string row, Env after) {
                    auto body = use(row,after);
                    if (castTo.annotationType != TypeAnnotationType.coercion) return body;
                    auto ok = arrayLength(row) ~ "=" ~ dimension(vec.num,after);
                    return "(if " ~ ok ~ " then " ~ body ~ " else " ~ fault(answerType) ~ ")";
                }
                if (!hasReceiverCall(castTo.e))
                    return bindAs(castTo.e,storage,env,(string row) => checkedRow(row,env));
                return stateValue(castTo.e,env,(string v, Env after) =>
                    checkedRow(coerceValue(v,castTo.e.type,storage,after),after));
            }
        if (projectedType(e,env) !is e.type) return stateValue(e,env,use);
        if (auto comp = cast(VectorForExp)e) return arrayComprehension(comp, env, use);
        if (auto branch = cast(IteExp)e) {
            auto storage = arrayTy(vec.next);
            alias Yield = string delegate(string, Env);
            string choice(Yield yieldRow) {
                string arm(CompoundExp block, Env entry) {
                    enforce(block && block.s.length, "empty branch in a vector expression");
                    auto last = block.s[$-1];
                    return statements(block.s[0..$-1], enterBlock(block, entry), stateAnswer, (Env local) {
                        string finish(string v, Env after) {
                            return yieldRow(v, leaveBlock(block, entry, after));
                        }
                        auto raw = sizedVector(last, local, (string row, Env after) =>
                            finish(coerceValue(row, vectorStorage(last.type), storage, after), after));
                        if (raw) return raw;
                        if (!hasReceiverCall(last))
                            return bindAs(last, storage, local, (string v) => finish(v, local));
                        return stateValue(last, local, (string v, Env after) =>
                            finish(coerceValue(v, last.type, storage, after), after));
                    });
                }
                return stateValue(branch.cond, env, (string test, Env after) =>
                    "(if " ~ test ~ " then " ~ withRankGuard(branch.cond, true, after, () => arm(branch.then, after)) ~
                    " else " ~ withRankGuard(branch.cond, false, after, () => arm(branch.othw, after)) ~ ")");
            }
            if (hasReceiverCall(branch)) return choice(use);
            // For value-only branches, bind the consumer once after selection.
            auto previous = answerType, target = typeName(storage, env);
            string selection;
            {
                auto saved = stateAnswer;
                answerType = target;
                stateAnswer = storage;
                scope(exit) { answerType = previous; stateAnswer = saved; }
                selection = choice((string row, Env _) => point(row));
            }
            return sequence(selection, target, previous, (string row) => use(row, env));
        }
        if (!call) return openedVector(e.type) ? stateValue(e,env,use) : null;
        auto callee = call.e;
        if (auto inst = cast(CallExp)callee) if (inst.isSquare) callee = inst.e;
        if (isPreludeSymbol(cast(Identifier)callee) != "vector") {
            if (auto application = vectorApplication(call, env, use)) return application;
            return openedVector(e.type) ? stateValue(e,env,use) : null;
        }
        auto args = cast(TupleExp)call.arg;
        if (!args || args.e.length != 2) return null;
        return stateValue(args.e[0], env, (string length, Env afterSize) =>
            stateValue(args.e[1], afterSize, (string value, Env afterInit) {
                auto n = coerceValue(length, args.e[0].type, ℕt(), afterSize);
                auto item = coerceValue(value, args.e[1].type, vec.next, afterInit);
                return use(arrayInit(n, item, typeName(vec.next, afterInit)), afterInit);
            }));
    }

    // An opened array has a vector type in the checker, but remains a
    // length/lookup pair everywhere a value is read, written or passed.
    private ArrayTy rowType(Expression type) {
        if (openedVector(type)) return arrayTy((cast(VectorTy)type).next);
        return cast(ArrayTy)type;
    }

    private Expression vectorStorage(Expression type) {
        if (auto vector = cast(VectorTy)type) return arrayTy(vector.next);
        return type;
    }

    // Unlike native vectors, a row read from a product can escape the
    // scope of its dimension. Preserve each dynamic field as a row, without
    // changing the representation of fixed fields next to it.
    private bool runtimeRow(Expression type, Env env) {
        return cast(VectorTy)type && !tupleFields(type,env);
    }

    private Expression fieldStorage(Expression type, Env env) {
        return runtimeRow(type,env) ? vectorStorage(type) : type;
    }

    private string fieldValue(string value, Expression type, Env env) {
        return runtimeRow(type,env) && !openedVector(type) ? rememberVector(value) : value;
    }

    private Expression projectedType(Expression e, Env env) {
        import ast.expression : CatExp, IndexExp;
        // A concatenation with a runtime length uses the same representation
        // as a vector read from a product. The size travels with its lookup.
        if (cast(CatExp)e) return fieldStorage(e.type,env);
        if (cast(VectorTy)e.type) if (auto i = cast(IndexExp)e)
            if (tupleFields(i.e.type,env)) return fieldStorage(e.type,env);
        return e.type;
    }

    private string rememberVector(string array) {
        auto handle = "%vector" ~ fresh();
        sizedVectors[handle] = array;
        return handle;
    }

    private string storeSizedVector(Expression e, Env env, string delegate(string,Env) use) {
        return sizedVector(e, env, (string array, Env after) {
            // A witness-backed vector already has the row representation in
            // its type. Only native vector declarations need an opaque handle.
            return use(openedVector(e.type) ? array : rememberVector(array), after);
        });
    }

    // A static refinement can leave a local value in row storage even
    // when its result or parameter type requires a native fixed vector.
    private bool acceptsRow(Expression wanted, Env env) {
        return cast(ArrayTy)wanted || cast(VectorTy)wanted && tupleFields(wanted,env);
    }

    private string sizedVectorAs(Expression e, Expression expected, Env env, string delegate(string) use) {
        auto vec = cast(VectorTy)e.type;
        if (!vec || !acceptsRow(expected,env)) return null;
        string row(string v, Env after) {
            return use(coerceValue(v, arrayTy(vec.next), expected, after));
        }
        if (cast(ArrayTy)expected) if (auto producer = dependentProducer(e,env))
            if (auto d = vectorApplication(producer,env,&row)) return d;
        return sizedVector(e, env, &row);
    }

    // A slice of a fixed vector can have a runtime-dependent length. A
    // source-resolved consumer can use the canonical array ABI for exactly
    // those parameters, retaining the ordinary qsym ABI for its other values.
    private struct SliceConsumer {
        string self;
        string[] sizes;
        string rank;
        bool decreasing, arrayResult;
        bool[] stored;
        string[] captures;
    }
    private SliceConsumer[FunctionDef] sliceConsumers;
    private FunctionDef[string] projectedFunctions;

    // A dependent producer already has a row ABI. Do not materialize a
    // fixed vector just to pass it to another row-capable function.
    private CallExp dependentProducer(Expression e, Env env) {
        auto call = cast(CallExp)e;
        if (!call || call.isSquare) return null;
        auto fd = sourceClosure(call.e,env).function_;
        return fd && cast(VectorTy)fd.ret && !fd.ret.isTupleTy ? call : null;
    }

    private bool rowArgument(Expression operand, Env env) {
        import ast.expression : CatExp, LetExp, SliceExp;
        while (auto let = cast(LetExp)operand) {
            auto source = let.isForward(true);
            if (!source) break;
            operand = source;
        }
        if (auto cat = cast(CatExp)operand)
            if (cast(VectorTy)operand.type && !hasReceiverCall(cat) &&
                (rowArgument(cat.e1,env) || rowArgument(cat.e2,env))) return true;
        // A range comprehension has the same row carrier in argument
        // position as it does in a local binding or in a return.
        if (auto comp = cast(VectorForExp)operand) {
            import qsymshape : compactRow;
            if (comp.fe.aggr.isRange && (!tupleFields(comp.type,env) || compactRow(comp))) return true;
        }
        auto id = cast(Identifier)operand;
        return openedVector(operand.type) || projectedType(operand, env) !is operand.type ||
               (cast(SliceExp)operand && !tupleFields(operand.type, env)) ||
               (id && splitValue(id.meaning, env) in sizedVectors) || dependentProducer(operand, env);
    }

    private string vectorApplication(CallExp call, Env env, string delegate(string,Env) yieldArray = null,
                                     GenericClosure nested = GenericClosure.init) {
        import ast.expression : LambdaExp, ReturnExp;
        import ast.type : FunTy, NumericType, isNumericTy;
        if (call.isSquare) return null;
        auto square = cast(CallExp)call.e;
        bool dimensioned = square && square.isSquare;
        auto closure = nested.function_ ? nested : sourceClosure(dimensioned ? square.e : call.e, env);
        if (dimensioned && !closure.function_ && cast(CallExp)square.e)
            return curriedClosure(square.e,env,(GenericClosure prefix) =>
                vectorApplication(call,env,yieldArray,prefix));
        auto outer = closure.function_;
        auto fd = outer;
        Expression[] dimensions;
        if (dimensioned) {
            if (!outer || !outer.isSquare || !outer.params.length ||
                !outer.body_ || outer.body_.s.length != 1) return null;
            foreach (p; outer.params) if (isNumericTy(p.vtype) != NumericType.ℕt) return null;
            if (outer.params.length == 1) dimensions = [square.arg];
            else {
                auto supplied = cast(TupleExp)square.arg;
                if (!supplied || supplied.e.length != outer.params.length) return null;
                dimensions = supplied.e;
            }
            auto ret = cast(ReturnExp)outer.body_.s[0];
            auto lambda = ret ? cast(LambdaExp)ret.e : null;
            if (!lambda) return null;
            fd = lambda.fd;
        } else {
            // A direct dependent application make(n) already carries its
            // dimension in the input. Named recursive uses identify the
            // currently projected function by its lexical binding.
            if (!yieldArray) return null;
            if (!fd) if (auto name = cast(Identifier)call.e)
                if (auto active = splitValue(name.meaning, env) in projectedFunctions) {
                    fd = outer = *active;
                    closure.captured = env;
                }
            if (!fd || fd.isSquare || fd.isTuple || fd.params.length != 1 ||
                (isNumericTy(fd.params[0].vtype) != NumericType.ℕt && !cast(ArrayTy)fd.params[0].vtype) ||
                !fd.body_) return null;
        }
        auto args = [call.arg];
        if (fd.isTuple) {
            auto tuple = cast(TupleExp)call.arg;
            if (!tuple) return null;
            args = tuple.e;
        }
        if (args.length != fd.params.length) return null;
        bool[] stored;
        bool any;
        foreach (i, arg; args) {
            auto v = cast(VectorTy)fd.params[i].vtype;
            bool array = v && rowArgument(arg, env);
            stored ~= array;
            any |= array;
        }
        auto active = fd in sliceConsumers;
        bool arrayResult = yieldArray !is null;
        if (!any && !active && !arrayResult && !nested.function_) return null;
        if (arrayResult && !cast(VectorTy)fd.ret) return null;
        if (active) {
            foreach (i, needsArray; stored)
                enforce(!needsArray || active.stored[i], "recursive PSI slice consumer changes its array parameters");
            stored = active.stored;
        }
        Expression[] carriers;
        auto projected = arrayResult ? vectorStorage(fd.ret) : fd.ret;
        // Preserve the same row representation when a function returns a
        // tuple of vectors indexed by a runtime length. A separate,
        // fixed dimension in the same tuple keeps its native vector type.
        if (dimensioned && !arrayResult && projected.hasAnyFreeVar(outer.ftype.names)) {
            import ast.expression : Id;
            Id[] hidden;
            foreach (j, dim; dimensions) {
                size_t n;
                if (!staticNatural(dim,env,n)) hidden ~= outer.ftype.names[j];
            }
            if (hidden.length) projected = unionStorage(projected, hidden);
        }
        bool varies = !projected.hasAnyFreeVar(outer.ftype.names);
        foreach (i, param; fd.params) {
            auto type = param.vtype;
            if (stored[i]) type = arrayTy((cast(VectorTy)type).next);
            varies &= !type.hasAnyFreeVar(outer.ftype.names);
            carriers ~= type;
        }
        if (!dimensioned && !varies) return null;
        string[] captures;
        if (outer.context) captures ~= splitValue(outer.context, closure.captured);
        foreach (d; outer.capturedDecls) captures ~= splitValue(d, closure.captured);
        string argument(Expression e, Expression carrier, Env entry, string delegate(string,Env) next) {
            if (!hasReceiverCall(e)) return bindAs(e, carrier, entry, (string v) => next(v, entry));
            return stateValue(e, entry, (string v, Env after) =>
                next(coerceValue(v, e.type, carrier, after), after));
        }
        string lower(string[] sizes, Env afterSize) {
            auto signature = cast(FunTy)call.e.type;
            auto argTypes = fd.isTuple ? tupleFields(signature.dom, env) : null;
            string apply(string fn, size_t i, string[] values, Env current) {
                if (i < args.length) {
                    // The PSI checker has substituted this call's dimension
                    // into its domain. Evaluate each actual in the caller's
                    // lexical scope, including slices whose bound is the
                    // caller's dimension in a recursive call to a shorter row.
                    enforce(!fd.isTuple || argTypes && argTypes.length == args.length, "invalid dependent argument tuple");
                    auto type = fd.isTuple ? argTypes[i] : signature.dom;
                    if (stored[i]) type = arrayTy((cast(VectorTy)type).next);
                    if (auto cached = call.arg in methodOperands) {
                        auto v = fd.isTuple ? text("get(", *cached, ",", i, ")") : *cached;
                        return apply(fn, i + 1, values ~ coerceValue(v, args[i].type, type, current), current);
                    }
                    return argument(args[i], type, current, (string v, Env after) => apply(fn, i + 1, values ~ v, after));
                }
                auto d = "(" ~ fn ~ ")(" ~ pack(values) ~ ")";
                if (!yieldArray) return d;
                auto valueType = typeName(vectorStorage(call.type), current);
                return sequence(d, valueType, answerType, (string v) => yieldArray(v, current));
            }
            string[] prefix = dimensioned && varies ? sizes : [];
            if (active) {
                enforce(active.captures == captures && active.arrayResult == arrayResult && (varies || active.sizes == sizes),
                        "recursive PSI slice consumer changes its captures or a native vector dimension");
                if (active.decreasing)
                    active.decreasing = decreases(RankField(0, active.rank, false), dimensioned ? square.arg : call.arg, env);
                recursive[active.self] = true;
                return apply(active.self, 0, prefix, afterSize);
            }
            auto inner = closure.captured.dup;
            auto packed = fresh(), self = fresh(), nativeSelf = fresh();
            auto count = args.length + prefix.length;
            if (dimensioned) foreach (i, p; outer.params)
                inner[p] = varies ? argAt(packed, i, count) : sizes[i];
            inner[fd] = nativeSelf;
            string[] types;
            foreach (_; prefix) types ~= "ℕ";
            foreach (i, param; fd.params) {
                types ~= typeName(carriers[i], inner);
                auto value = argAt(packed, i + prefix.length, count);
                inner[param] = stored[i] ? rememberVector(value) : value;
            }
            auto domain = packType(types), result = typeName(projected, inner);
            string fn;
            {
                auto saved = answerType;
                answerType = result;
                recursive[nativeSelf] = recursive[self] = false;
                // Decreasing-call staging needs a single natural-valued rank.
                bool singleRank = varies && outer.params.length == 1 && isNumericTy(outer.params[0].vtype) == NumericType.ℕt;
                sliceConsumers[fd] = SliceConsumer(self, sizes, inner[outer.params[0]], singleRank, arrayResult, stored, captures);
                if (!dimensioned) projectedFunctions[nativeSelf] = fd;
                scope(exit) {
                    projectedFunctions.remove(nativeSelf);
                    sliceConsumers.remove(fd); recursive.remove(nativeSelf); recursive.remove(self); answerType = saved;
                }
                auto body = functionBody(fd, inner, 0, projected);
                enforce(!recursive[nativeSelf], "a first-class recursive slice consumer requires its native vector ABI");
                fn = "λ(" ~ packed ~ ":" ~ domain ~ ")." ~ body;
                if (recursive[self]) {
                    if (!sourceStage && sliceConsumers[fd].decreasing && !(arrayResult && tagged)) {
                        auto argument = fresh();
                        auto type = "(" ~ domain ~ "→" ~ kernelType(result) ~ ")";
                        auto rank = argAt(argument, 0, count);
                        fn = "(λ(" ~ argument ~ ":" ~ domain ~ ")." ~
                             stagedCall(self, fn, type, result, domain, rank ~ "+1", argument) ~ ")";
                    } else fn = sourceFixed(self, fn, result, domain);
                }
            }
            return apply(fn, 0, prefix, afterSize);
        }
        string bounds(size_t i, string[] values, Env env) {
            if (i == dimensions.length) return lower(values, env);
            return argument(dimensions[i], outer.params[i].vtype, env,
                (string n, Env after) => bounds(i+1, values ~ n, after));
        }
        return bounds(0, null, env);
    }

    // A dependent producer can return a runtime row even when substitution
    // makes this call's result a fixed vector. At that boundary materialize
    // the requested fields from one evaluation of the producer.
    private string fixedResult(CallExp c, Env env) {
        auto vec = cast(VectorTy)c.type;
        if (!vec || c.isSquare) return null;
        auto fields = tupleFields(vec,env);
        if (!fields) return null;
        if (!dependentProducer(c,env)) return null;
        return vectorApplication(c,env,(string row, Env after) {
            string[] items;
            foreach (i; 0..fields.length) items ~= arrayEntry(row,text(i));
            return point("(" ~ tupleValue(items) ~ ":" ~ typeName(vec,after) ~ ")");
        });
    }

    string literalVector(CallExp c, Env env) {
        auto vec = cast(VectorTy)c.type;
        auto fields = vec ? tupleFields(vec, env) : null;
        if (!fields) return null;
        auto callee = c.e;
        if (auto inst = cast(CallExp)callee) if (inst.isSquare) callee = inst.e;
        if (isPreludeSymbol(cast(Identifier)callee) != "vector") return null;
        // A statically natural size discharges both checks in prelude.vector.
        // Evaluate its initializer once, even for a vector with no elements.
        auto args = cast(TupleExp)c.arg;
        size_t length;
        if (!args || args.e.length != 2 || !staticNatural(args.e[0], env, length) || fields.length != length) return null;
        return bindValues(args.e, env, [], (vs) {
            auto x = coerceValue(vs[1], args.e[1].type, vec.next, env);
            string[] items;
            items.length = length;
            items[] = x;
            return point("(" ~ tupleValue(items) ~ ":" ~ typeName(vec,env) ~ ")");
        });
    }

    // A comprehension invokes its element kernel once per visited position.
    // The state contains the completed prefix, so later indexed reads share
    // all draws. Exactly size + 1 unfoldings suffice for any finite input.
    private string arrayComprehension(VectorForExp comp, Env env, string delegate(string, Env) use) {
        import ast.type : Bool, isSubtype, ℤt;
        auto fd = comp.fd;
        auto input = typeForDecl(fd.params[0]);
        auto cod = typeName(fd.ret, env), result = arrayType(cod);
        string collect(string size, string delegate(string) element, Env after) {
            auto fn = fresh(), rec = fresh(), state = fresh();
            auto st = "(ℕ×" ~ result ~ ")";
            auto i = "get(" ~ state ~ ",0)", output = "get(" ~ state ~ ",1)";
            auto next = sequence(fn ~ "(" ~ element(i) ~ ")", cod, result, (string v) =>
                rec ~ "((" ~ i ~ "+1," ~ arrayReplace(output, i, v, cod) ~ "))");
            auto init = "(0," ~ arrayInit(size, "undefined(" ~ cod ~ ")", cod) ~ ")";
            auto kernel = "λ(" ~ state ~ ":" ~ st ~ ").(if " ~ i ~ "<" ~ size ~ " then " ~ next ~ " else " ~ point(output) ~ ")";
            auto run = sourceStage ? sourceFixed(rec, kernel, result, st) ~ "(" ~ init ~ ")"
                                   : stagedCall(rec, kernel, "(" ~ st ~ "→" ~ kernelType(result) ~ ")", result, st, size ~ "+1", init);
            run = "(λ(" ~ fn ~ ":" ~ typeName(typeForDecl(fd), env) ~ ")." ~ run ~ ")(" ~ functionValue(fd, env) ~ ")";
            return sequence(run, result, answerType, (string row) => use(row, after));
        }
        if (auto c = comp.fe.aggr.isContainer) {
            auto iterable = c.e;
            string map(string a, Env after) {
                return collect(arrayLength(a), (string i) => arrayEntry(a, i), after);
            }
            if (cast(ArrayTy)iterable.type) return stateValue(iterable, env, &map);
            return sizedVector(iterable, env, &map);
        }
        auto r = comp.fe.aggr.isRange;
        if (!r || !isSubtype(r.left.type, ℤt()) || !isSubtype(r.right.type, ℤt())) return null;
        if (r.step && (r.leftExclusive || !r.rightExclusive || !isSubtype(r.step.type, ℤt()))) return null;
        return stateValue(r.left, env, (string l, Env start) => stateValue(r.right, start, (string h, Env end) {
            auto low = coerceValue(l, r.left.type, ℤt(), start);
            auto high = coerceValue(h, r.right.type, ℤt(), end);
            auto first = r.leftExclusive ? "(" ~ low ~ "+1)" : low;
            auto limit = r.rightExclusive ? high : "(" ~ high ~ "+1)";
            string run(string step, Env entry) {
                auto count = "floorN(max(0," ~ limit ~ "-" ~ first ~ "))";
                if (r.step) {
                    // The checker admits a runtime stride only on [low..high).
                    // A negative stride visits low, low+s, ... while above high.
                    count = "(if 0<" ~ step ~ " then floorN(max(0,(" ~ high ~ "-" ~ low ~ "+" ~ step ~ "-1)/" ~ step ~ "))" ~
                         " else floorN(max(0,(" ~ low ~ "-" ~ high ~ "-" ~ step ~ "-1)/(-" ~ step ~ "))))";
                }
                auto k = collect(count, (string i) {
                    auto value = "(" ~ first ~ "+" ~ step ~ "*" ~ i ~ ")";
                    if (input is Bool()) return "(" ~ value ~ "≠0)";
                    if (isSubtype(input, ℕt())) return "floorN(" ~ value ~ ")";
                    return coerceValue(value, ℤt(), input, entry);
                }, entry);
                return r.step ? "(if " ~ step ~ "=0 then " ~ fault(answerType) ~ " else " ~ k ~ ")" : k;
            }
            return r.step ? stateValue(r.step, end, (string s, Env after) => run(coerceValue(s, r.step.type, ℤt(), after), after))
                          : run("1", end);
        }));
    }

    string vectorComprehension(VectorForExp comp, Env env) {
        auto fd = comp.fd;
        auto input = typeForDecl(fd.params[0]);
        auto cod = typeName(fd.ret, env), result = typeName(comp.type, env);
        if (cast(ArrayTy)comp.type)
            if (auto kernel = arrayComprehension(comp, env, (string row, Env _) => point(row))) return kernel;
        auto fn = fresh();
        string applyAt(string value) { return fn ~ "(" ~ value ~ ")"; }

        string fixedVector(string[] arguments) {
            string[] elements;
            foreach (i; 0..arguments.length) elements ~= fresh();
            auto body = point("(" ~ tupleValue(elements) ~ ":" ~ result ~ ")");
            // Nest the continuations from right to left; draws still run from
            // left to right, without recursively expanding them on the host.
            foreach_reverse (i; 0..arguments.length)
                body = sequence(applyAt(arguments[i]), cod, result, (_) => body, elements[i]);
            return body;
        }

        string build() {
            if (auto range = comp.fe.aggr.isRange) {
                auto vec = cast(VectorTy)comp.type;
                auto l = range.left.asIntegerConstant(true), r = range.right.asIntegerConstant(true);
                enforce(vec && vec.isTupleTy && l && r, text("vector comprehension needs a statically known range at ", comp.loc));
                auto step = ℤ(1);
                if (range.step) {
                    auto s = range.step.asIntegerConstant(true);
                    enforce(!!s && s.get()!=0, text("vector comprehension requires a nonzero static step at ", comp.loc));
                    step = s.get();
                }
                auto anchor = range.leftExclusive==range.rightExclusive ? (l.get()+r.get())>>1 :
                              range.leftExclusive ? r.get() : l.get();
                auto adjust = floormod(anchor-l.get(),step);
                if (range.leftExclusive && adjust==0) adjust=step;
                string[] values;
                auto value = l.get()+adjust;
                foreach (i; 0..vec.length) {
                    if (typeName(input,env)=="𝔹") values ~= value==0 ? "false" : "true";
                    else values ~= text("(",value,":",typeName(input,env),")");
                    value += step;
                }
                return fixedVector(values);
            }
            auto container = comp.fe.aggr.isContainer;
            enforce(!!container, text("unknown PSI comprehension iterator at ", comp.loc));
            auto iterable = container.e;
            return bindValue(iterable,env,(a) {
                if (auto fields = iterable.type.isTupleTy) {
                    string[] values;
                    foreach (i; 0..fields.length)
                        values ~= coerceValue(text("get(",a,",",i,")"),fields[i],input,env);
                    return fixedVector(values);
                }
                throw new Exception(text("comprehension needs a known vector length or an array at ", comp.loc));
            });
        }
        auto body = build();
        return "(λ(" ~ fn ~ ":" ~ typeName(typeForDecl(fd),env) ~ ")." ~ body ~ ")(" ~ functionValue(fd,env) ~ ")";
    }
}
