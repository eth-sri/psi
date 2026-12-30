// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleanliteral;

// Interpret the checked sym literal in its written coordinates. This reader
// shares only syntax with the qsym emitter, not its change of coordinates.
mixin template LeanLiterals() {
    import ast.expression, ast.type;
    import std.conv : text;
    import qsymtensorliteral : IndexedTerm, pointLiteral;
    import qsymsample : parseSampleLiteral, SampleLiteral;

    bool literals;
    string literalKernel(CallExp call, Locals env, Expression result, bool asValue = false) {
        auto tuple = cast(TupleExp)call.arg;
        auto args = tuple ? tuple.e : [call.arg];
        auto source = args[0].asStringConstant();
        if (!source) return null;
        auto spec = parseSampleLiteral(source.get());
        import qsymtensorliteral : momentDerivative;
        if (auto m = momentDerivative(spec)) {
            if (asValue) return null;
            string[] values;
            string collectArgument(size_t i) {
                if (i < args.length) return read(args[i],env,result,(v) {
                    values ~= v;
                    return collectArgument(i+1);
                });
                auto op = checked ? "checkedMomentDerivative" : "momentDerivativeAt";
                return point(op ~ " " ~ paren(values[m.callback]) ~ " " ~ paren(values[m.point]));
            }
            return collectArgument(1);
        }
        auto atom = pointLiteral(spec);
        if (spec.parameters.length + 1 != args.length) return null;
        if (!atom.point) return asValue ? null : realKernel(spec,call,args,env,result);
        literals = true;
        unions = true;

        // An indexed expression collects a sequence of domain tests in
        // evaluation order. Parenthesize only at a scope boundary (a sum,
        // mask or tabulation). In particular, appending the guards of the
        // right operand must not introduce a second, nested conjunction.
        struct Operand { string term; Expression type; string[] valid; }
        Operand[string] params;
        string domain(string[] tests) {
            if (!tests.length) return null;
            // Emit a left fold without repeatedly copying long prefixes.
            string result;
            foreach (_; 1 .. tests.length) result ~= "Value.and (";
            result ~= tests[0];
            foreach (test; tests[1 .. $]) result ~= ") " ~ paren(test);
            return result;
        }
        string asReal(Operand v) { return widenValue(v.term, v.type, ℝ()); }
        Operand valueOf(IndexedTerm t, Operand[string] scope_, Expression target = null) {
            visit();
            if (t.op == "var") {
                if (auto v = t.name in scope_) return *v;
                if (atom.indexed || t.name == spec.results[0]) throw unsupported(call);
                if (t.name == "π" || t.name == "pi") return Operand("some Functions.pi", ℝ());
                if (t.name == "e") return Operand("some Functions.e", ℝ());
                auto external = local(t.name, "sym");
                externalReals[t.name] = external;
                return Operand("some " ~ external, ℝ());
            }
            if (t.op == "number") return Operand("some (" ~ t.name ~ " : ℕ)", ℕt());
            if (t.op == "^" && t.args[0].op == "var" && t.args[0].name == "e" && "e" !in scope_) {
                auto v = valueOf(t.args[1], scope_);
                return Operand("Functions.expR.apply " ~ paren(asReal(v)), ℝ(), v.valid);
            }
            if (t.op == "*") {
                IndexedTerm[] guards, factors;
                t.partition(guards, factors);
                if (guards.length) {
                    string off;
                    string[] valid;
                    foreach (g; guards) {
                        auto p = valueOf(g, scope_);
                        auto test = p.valid ? "Binding.guardValue " ~ paren(domain(p.valid)) ~ " " ~ paren(p.term) : p.term;
                        auto veto = "Binding.holdsValue (Value.not " ~ paren(test) ~ ")";
                        off = off ? "Value.or " ~ paren(off) ~ " " ~ paren(veto) : veto;
                        valid ~= "Binding.holdsValue " ~ paren(test);
                    }
                    auto product = "some ((1 : ℤ) : ℝ)";
                    foreach (f; factors) {
                        auto x = valueOf(f, scope_);
                        product = "mulR " ~ paren(product) ~ " " ~ paren(asReal(x));
                        valid ~= x.valid;
                    }
                    auto term = "RowChoice.select " ~ paren(off) ~ " (some ((0 : ℤ) : ℝ)) " ~ paren(product);
                    return Operand(term, ℝ(), ["Value.or " ~ paren(off) ~ " " ~ paren(domain(valid))]);
                }
            }
            auto a = valueOf(t.args[0], scope_);
            if (t.op == "gaussianPrimitive") {
                auto x = local("u", fresh());
                auto tail = "Value.le (some " ~ x ~ ") " ~ paren(asReal(a));
                auto square = "some (" ~ x ~ " ^ (2 : ℕ))";
                auto f = "Functions.expR.apply (negR (" ~ square ~ "))";
                auto weight = "fun " ~ x ~ " : ℝ => Value.mask (" ~ tail ~ ") (" ~ f ~ ")";
                return Operand("Distribution.massValue (Distribution.weightValue (some " ~ weight ~
                    ") Distribution.lebesgueValue)", ℝ(), a.valid);
            }
            if (t.op == "iverson") return a;
            if (t.op == "neg") return Operand("negR " ~ paren(asReal(a)), ℝ(), a.valid);
            if (t.op == "sum" || t.op == "tabulate") {
                auto n = paren(castValue(a.term, a.type, ℕt()));
                auto i = local(t.name, fresh());
                auto inner = scope_.dup;
                inner[t.name] = Operand("some " ~ i, ℕt());
                auto binder = n ~ " (fun " ~ i ~ " => ";
                if (t.op == "sum") {
                    auto v = valueOf(t.args[1], inner);
                    auto valid = a.valid;
                    if (v.valid) valid ~= "Sym.all " ~ binder ~ domain(v.valid) ~ ")";
                    return Operand("Sym.sum " ~ binder ~ asReal(v) ~ ")", ℝ(), valid);
                }
                if (auto fixed = cast(VectorTy)shape(target)) if (auto fields = fixed.isTupleTy) {
                    auto sameSize = fields.length ? text("eqZ (toInt ", n, ") (some ", fields.length, ")")
                        : "Value.not (nonzeroZ (toInt " ~ n ~ "))";
                    auto valid = a.valid ~ sameSize;
                    string[] entries;
                    foreach (j; 0 .. fields.length) {
                        inner[t.name] = Operand(text("some (", j, " : ℕ)"), ℕt());
                        auto v = valueOf(t.args[1], inner, fixed.next);
                        entries ~= widenValue(v.term, v.type, fixed.next);
                        valid ~= v.valid;
                    }
                    return Operand(product(fields, entries), target, valid);
                }
                auto item = rowElement(target);
                if (!item) throw unsupported(call);
                auto v = valueOf(t.args[1], inner, item);
                auto entry = widenValue(v.term, v.type, item);
                if (v.valid) entry = "Binding.guardValue " ~ paren(domain(v.valid)) ~ " " ~ paren(entry);
                return Operand("Sym.tabulate " ~ binder ~ entry ~ ")", target, a.valid);
            }
            auto vec = cast(VectorTy)shape(a.type);
            auto fields = vec ? vec.isTupleTy : null;
            auto size = fields ? text("some (", fields.length, " : ℕ)") : "rowLength " ~ paren(a.term);
            if (t.op == "length") return Operand(size, ℕt(), a.valid);
            if (t.args.length != 2) throw unsupported(call);
            auto b = valueOf(t.args[1], scope_);
            auto valid = a.valid ~ b.valid;
            if (t.op == "get") {
                auto item = fields ? vec.next : rowElement(a.type);
                if (!item) throw unsupported(call);
                auto i = paren(castValue(b.term, b.type, ℕt()));
                auto n = paren(size);
                auto access = paren(a.term) ~ " " ~ i;
                auto test = "Functions.ltN.apply " ~ i ~ " " ~ n;
                if (!isNumericTy(item)) return Operand((fields ? "Tensor.getValue " : "lookupRow ") ~ access, item,
                    valid ~ test);
                auto zero = item is Bool() ? "some false" : item is ℝ() ? "some ((0 : ℤ) : ℝ)" :
                    "some (0 : " ~ carrier(item) ~ ")";
                auto entry = fields ? "RowChoice.select " ~ paren(test) ~ " (Tensor.getValue " ~ access ~ ") " ~ paren(zero)
                    : "Sym.entry " ~ paren(zero) ~ " " ~ access;
                return Operand(entry, item, valid ~ ("Sym.accessible " ~ n ~ " " ~ i));
            }
            auto op = t.op == "+" ? "addR" : t.op == "-" ? "subR" : t.op == "*" ? "mulR" :
                t.op == "^" ? "Functions.powerR.apply" : null;
            auto x = paren(asReal(a)), y = paren(asReal(b));
            if (op) return Operand(op ~ " " ~ x ~ " " ~ y, ℝ(), valid);
            if (t.op == "=") return Operand("eqR " ~ x ~ " " ~ y, Bool(), valid);
            // Negating equality twice is not definitionally the same on
            // a partial Boolean. Read inequality as a nonzero difference.
            if (t.op == "!=") return Operand("nonzeroR (subR " ~ x ~ " " ~ y ~ ")", Bool(), valid);
            auto less = t.op == "<" || t.op == ">";
            if (!less && t.op != "<=" && t.op != ">=") throw unsupported(call);
            auto order = t.op[0] == '<' ? x ~ " " ~ y : y ~ " " ~ x;
            return Operand((less ? "Value.lt " : "Value.le ") ~ order, Bool(), valid);
        }
        Operand coordinate(IndexedTerm t) {
            auto name = spec.results[0];
            if (t.op == "var" && t.name == name) return Operand(".output");
            if (t.op == "neg") {
                auto x = coordinate(t.args[0]);
                return Operand(".neg " ~ paren(x.term), null, x.valid);
            }
            if (t.op != "+" && t.op != "-") throw unsupported(call);
            bool left = t.args[0].hasFreeIndex(name);
            auto x = coordinate(t.args[left ? 0 : 1]);
            auto c = valueOf(t.args[left ? 1 : 0], params);
            auto op = t.op == "+" ? (left ? ".add " : ".addLeft ") : (left ? ".sub " : ".subFrom ");
            auto arguments = left ? paren(x.term) ~ " " ~ paren(asReal(c)) : paren(asReal(c)) ~ " " ~ paren(x.term);
            return Operand(op ~ arguments, null, c.valid ~ x.valid);
        }
        string collect(size_t i) {
            if (i < args.length) {
                string next(string v) {
                    params[spec.parameters[i-1]] = Operand(v, args[i].type);
                    return collect(i+1);
                }
                if (!asValue) return read(args[i], env, result, &next);
                auto v = atomic(args[i], env);
                return v ? next(v) : null;
            }
            auto p = valueOf(atom.point, params, result);
            auto term = widenValue(p.term, p.type, result);
            if (!atom.identity(spec.results[0])) {
                auto axis = coordinate(atom.axis);
                term = "Sym.pull " ~ paren(term) ~ " " ~ paren(axis.term);
                p.valid ~= axis.valid;
            }
            if (asValue) return p.valid ? null : term;
            auto d = point(term);
            return p.valid ? "Sym.domain " ~ paren(domain(p.valid)) ~ " " ~ paren(d) : d;
        }
        return collect(1);
    }

    // Read the scalar fragment of a sym density directly into the source
    // model. No qsym term, normalized distribution or inferred weight is
    // used. Every output coordinate must have a source of its own.
    private string realKernel(SampleLiteral spec, CallExp call, Expression[] args, Locals env, Expression result) {
        import qsym.spec : Pattern, Parser, pattern;
        import qsymjoint : kernelBody;
        import std.algorithm : canFind;
        auto axes = spec.results;
        auto fields = call.type.isTupleTy;
        if (axes.length == 1) {
            if (call.type !is ℝ()) return null;
        } else {
            if (!fields || fields.length != axes.length || !fields.length) return null;
            foreach (i; 0 .. fields.length) if (fields[i] !is ℝ()) return null;
        }
        auto expr = Parser(kernelBody(spec)).parseRawExpression();
        alias Inputs = string[string];
        bool mentions(Pattern p, string name) {
            if (p.binder == name) return false;
            if (p.name == name && !p.called) return true;
            foreach (a; p.args) if (mentions(a,name)) return true;
            return false;
        }
        // A natural expression must remain natural until its use as a
        // real. In particular, widening a recursive function before
        // taking its fixed point would change its argument domain.
        Inputs naturals;
        bool nat(string ty) { return ty == "ℕ" || ty == "Nat"; }
        string natural(Pattern p, Inputs locals, Inputs functions = null) {
            visit();
            auto a = p.args;
            if (!a.length && !p.called) {
                if (p.name == "#" && p.number >= 0) return text("some (",p.number," : ℕ)");
                return locals.get(p.name,null);
            }
            if (p.name == "$ascribe" && p.annotation && nat(p.annotation.name))
                return natural(a[0],locals,functions);
            if (p.name == "$add" || p.name == "$mul") {
                auto x = natural(a[0],locals,functions);
                if (!x) return null;
                auto y = natural(a[1],locals,functions);
                return y ? (p.name == "$add" ? "addN " : "mulN ") ~ paren(x) ~ " " ~ paren(y) : null;
            }
            if (p.called && a.length == 1) if (auto f = p.name in functions) {
                auto arg = natural(a[0],locals,functions);
                return arg ? "Option.bind " ~ paren(arg) ~ " " ~ *f : null;
            }
            if (p.name != "$apply") return null;
            auto fn = a[0];
            auto arg = natural(a[1],locals,functions);
            if (!arg) return null;
            auto inner = locals.dup;
            auto scope_ = functions.dup;
            string fix;
            if (fn.name == "$fix") {
                auto ty = fn.annotation;
                if (ty.name != "arrow" || ty.args.length != 2 ||
                        !nat(ty.args[0].name) || !nat(ty.args[1].name)) return null;
                auto name = fresh();
                fix = "Recursion.fixedValue (some fun " ~ name ~ " : ℕ → Option ℕ => ";
                inner.remove(fn.binder);
                scope_[fn.binder] = name;
                fn = fn.args[0];
            }
            if (fn.name != "$lambda" || fn.args.length != 1 || !nat(fn.annotation.name)) return null;
            auto v = fresh();
            inner[fn.binder] = "some " ~ v;
            scope_.remove(fn.binder);
            auto b = natural(fn.args[0],inner,scope_);
            if (!b) return null;
            auto body = fix ~ "some fun " ~ v ~ " : ℕ => " ~ b ~ (fix ? ")" : "");
            return "Option.bind " ~ paren(body) ~ " (Option.bind " ~ paren(arg) ~ ")";
        }
        string realTerm(Pattern t, Inputs values) {
            visit();
            auto a = t.args;
            if (!a.length && !t.called) {
                if (t.name == "#") return text("some ((", t.number, " : ℤ) : ℝ)");
                if (auto v = t.name in values) return *v;
                if (axes.canFind(t.name)) throw unsupported(call);
                if (t.name == "π" || t.name == "pi") return "some Functions.pi";
                if (t.name == "e") return "some Functions.e";
                auto external = local(t.name, "sym");
                externalReals[t.name] = external;
                return "some " ~ external;
            }
            if (t.name == "$apply" && a[0].name == "$lambda" && a[0].args.length == 1 &&
                    (a[0].annotation.name == "ℝ" || a[0].annotation.name == "Real")) {
                auto arg = realTerm(a[1],values), x = fresh();
                auto inner = values.dup;
                inner[a[0].binder] = "some " ~ x;
                auto outer = naturals;
                naturals = naturals.dup;
                naturals.remove(a[0].binder);
                scope (exit) naturals = outer;
                return "Option.bind " ~ paren(arg) ~ " (fun " ~ x ~ " : ℝ => " ~
                    realTerm(a[0].args[0],inner) ~ ")";
            }
            if (t.name == "$apply" || t.name == "$add" && naturals.length)
                if (auto n = natural(t,naturals)) return "realOfNat " ~ paren(n);
            if (t.name == "$mul") {
                // A bracket masks the whole product. Keep its evaluation
                // order even when a later factor could be undefined.
                string[] tests;
                string factor(Pattern p) {
                    if (p.name == "$iverson") {
                        tests ~= realTerm(p.args[0], values);
                        return null;
                    }
                    if (p.name != "$mul") return realTerm(p, values);
                    auto l = p.args[0], r = p.args[1];
                    if (l.name == "#" && r.name == "$inv" && r.args[0].name == "#" &&
                            r.args[0].number > 0)
                        return text("some (literalReal (", l.number, " / ", r.args[0].number, "))");
                    auto u = factor(l), v = factor(r);
                    return !u ? v : !v ? u : "mulR " ~ paren(u) ~ " " ~ paren(v);
                }
                auto product = factor(t);
                if (!product) product = "some ((1 : ℤ) : ℝ)";
                foreach_reverse (test; tests)
                    product = "Value.mask " ~ paren(test) ~ " " ~ paren(product);
                return product;
            }
            if (!a.length) throw unsupported(call);
            auto x = paren(realTerm(a[0],values));
            if (a.length == 1) switch (t.name) {
                case "$neg": return "negR " ~ x;
                case "$abs": return "Value.abs " ~ x;
                case "$iverson": return "bitReal " ~ x;
                case "sqrt": return "Functions.sqrtR.apply " ~ x;
                case "exp": return "Functions.expR.apply " ~ x;
                case "$inv": return "Value.inv " ~ x;
                default: throw unsupported(call);
            }
            if (a.length != 2) throw unsupported(call);
            if (t.name == "$pow" && a[1].name == "#" && a[1].number >= 0)
                return text("Option.map (fun v : ℝ => v ^ (",a[1].number," : ℕ)) ",x);
            auto op = t.name == "$add" ? "addR" : t.name == "$le" ? "Value.le" :
                t.name == "$lt" ? "Value.lt" : t.name == "$pow" ? "Functions.powerR.apply" :
                t.name == "and" ? "Value.and" :
                t.name == "or" ? "Value.or" : null;
            if (!op) throw unsupported(call);
            return op ~ " " ~ x ~ " " ~ paren(realTerm(a[1],values));
        }
        string coordinate(Pattern p) {
            if (p.name == "$distributionApply") {
                auto axis = p.args[1].name;
                if (!axes.canFind(axis) || p.args[1].args.length) throw unsupported(call);
                return axis;
            }
            string found;
            foreach (a; p.args) if (auto name = coordinate(a)) {
                if (found && found != name) throw unsupported(call);
                found = name;
            }
            return found;
        }
        string plus(string a, string b) { return "Sym.plus " ~ paren(a) ~ " " ~ paren(b); }
        string scale(string w, string d) { return "Sym.scale " ~ paren(w) ~ " " ~ paren(d); }
        string sourceOf(Pattern t, string axis, Inputs values) {
            auto a = t.args;
            if (t.name == "$add") return plus(sourceOf(a[0],axis,values), sourceOf(a[1],axis,values));
            if (t.name == "$distributionApply" && a[1].name == axis) {
                if (a[0].name == "λ" && !a[0].called) return "Sym.lebesgue";
                if ((a[0].name == "δ" || a[0].name == "dirac") && a[0].args.length == 1)
                    return "ret " ~ paren(realTerm(a[0].args[0],values));
            }
            if (t.name != "$mul") throw unsupported(call);
            auto left = coordinate(a[0]), right = coordinate(a[1]);
            if (!!left == !!right) throw unsupported(call);
            auto law = left ? a[0] : a[1], weight = left ? a[1] : a[0];
            auto d = sourceOf(law,axis,values);
            if (law.name == "$distributionApply" && law.args[0].name != "λ" && !mentions(weight,axis))
                return scale(realTerm(weight,values),d);
            auto x = fresh(), inner = values.dup;
            inner[axis] = "some " ~ x;
            return "Sym.weight " ~ paren(d) ~ " fun " ~ x ~ " => " ~ realTerm(weight,inner);
        }
        // A sum can have a different dependency order in each summand.
        // Draw each coordinate once in dependency order and return the
        // resulting tuple in the written order, retaining correlations.
        string joint(Pattern t, Inputs params) {
            if (t.name == "$add") return plus(joint(t.args[0],params),joint(t.args[1],params));
            Pattern[string] sources;
            Pattern weight, predicate;
            bool masksOnly = true;
            void split(Pattern p) {
                if (p.name == "$mul") {
                    split(p.args[0]);
                    split(p.args[1]);
                } else if (auto axis = coordinate(p)) {
                    if (axis in sources) throw unsupported(call);
                    sources[axis] = p;
                } else {
                    weight = weight ? pattern("$mul",[weight,p]) : p;
                    if (p.name != "$iverson") masksOnly = false;
                    else predicate = predicate ? pattern("and",[predicate,p.args[0]]) : p.args[0];
                }
            }
            split(t);
            if (sources.length != axes.length) throw unsupported(call);
            string prefix, restricted;
            auto inputs = params.dup;
            while (sources.length) {
                auto pending = sources.length;
                foreach (name; axes) {
                    auto law = sources.get(name,null);
                    if (!law) continue;
                    bool ready = true;
                    foreach (other; sources.keys)
                        if (other != name && mentions(law,other)) ready = false;
                    if (!ready) continue;
                    auto binder = fresh();
                    // With only bracket factors the last Lebesgue integral
                    // is a restricted pushforward. Keep its predicate and map
                    // separate, just as the literal language does.
                    if (sources.length == 1 && masksOnly && predicate &&
                            law.name == "$distributionApply" && law.args[0].name == "λ" && !law.args[0].called)
                        restricted = binder;
                    else prefix ~= "sample " ~ paren(sourceOf(law,name,inputs)) ~ " fun " ~ binder ~ " =>\n";
                    inputs[name] = "some " ~ binder;
                    sources.remove(name);
                }
                if (pending == sources.length) throw unsupported(call);
            }
            string[] entries;
            foreach (name; axes) entries ~= inputs[name];
            if (restricted)
                return prefix ~ "Sym.restricted (fun " ~ restricted ~ " => " ~ realTerm(predicate,inputs) ~
                    ") (fun " ~ restricted ~ " => " ~ product(fields,entries) ~ ")";
            auto values = "ret " ~ paren(product(fields,entries));
            return prefix ~ (weight ? scale(realTerm(weight,inputs),values) : values);
        }
        literals = true;
        unions = true;
        Inputs params;
        string collect(size_t i) {
            if (i < args.length) return read(args[i],env,result,(v) {
                params[spec.parameters[i-1]] = widenValue(v,args[i].type,ℝ());
                if (args[i].type is ℕt()) naturals[spec.parameters[i-1]] = v;
                return collect(i+1);
            });
            auto d = axes.length == 1 ? sourceOf(expr,axes[0],params) : joint(expr,params);
            return checked ? "draw " ~ paren(d) : d;
        }
        return collect(1);
    }
}
