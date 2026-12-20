// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleanliteral;

// Interpret the checked sym literal in its written coordinates. This reader
// shares only syntax with the qsym emitter, not its change of coordinates.
mixin template LeanLiterals() {
    import ast.expression, ast.type;
    import std.conv : text;
    import qsymtensorliteral : IndexedTerm, pointLiteral;
    import qsymsample : parseSampleLiteral;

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
        if (!atom.point || spec.parameters.length + 1 != args.length) return null;
        literals = true;
        unions = true;

        struct Operand { string term; Expression type; string valid; }
        Operand[string] params;
        string both(string a, string b) {
            return !a ? b : !b ? a : "Value.and " ~ paren(a) ~ " " ~ paren(b);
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
                    string off, valid;
                    foreach (g; guards) {
                        auto p = valueOf(g, scope_);
                        auto test = p.valid ? "Binding.guardValue " ~ paren(p.valid) ~ " " ~ paren(p.term) : p.term;
                        auto veto = "Binding.holdsValue (Value.not " ~ paren(test) ~ ")";
                        off = off ? "Value.or " ~ paren(off) ~ " " ~ paren(veto) : veto;
                        valid = both(valid, "Binding.holdsValue " ~ paren(test));
                    }
                    auto product = "some ((1 : ℤ) : ℝ)";
                    foreach (f; factors) {
                        auto x = valueOf(f, scope_);
                        product = "mulR " ~ paren(product) ~ " " ~ paren(asReal(x));
                        valid = both(valid, x.valid);
                    }
                    auto term = "RowChoice.select " ~ paren(off) ~ " (some ((0 : ℤ) : ℝ)) " ~ paren(product);
                    return Operand(term, ℝ(), "Value.or " ~ paren(off) ~ " " ~ paren(valid));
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
                    auto valid = v.valid ? "Sym.all " ~ binder ~ v.valid ~ ")" : null;
                    return Operand("Sym.sum " ~ binder ~ asReal(v) ~ ")", ℝ(), both(a.valid, valid));
                }
                if (auto fixed = cast(VectorTy)shape(target)) if (auto fields = fixed.isTupleTy) {
                    auto sameSize = fields.length ? text("eqZ (toInt ", n, ") (some ", fields.length, ")")
                        : "Value.not (nonzeroZ (toInt " ~ n ~ "))";
                    auto valid = both(a.valid, sameSize);
                    string[] entries;
                    foreach (j; 0 .. fields.length) {
                        inner[t.name] = Operand(text("some (", j, " : ℕ)"), ℕt());
                        auto v = valueOf(t.args[1], inner, fixed.next);
                        entries ~= widenValue(v.term, v.type, fixed.next);
                        valid = both(valid, v.valid);
                    }
                    return Operand(product(fields, entries), target, valid);
                }
                auto item = rowElement(target);
                if (!item) throw unsupported(call);
                auto v = valueOf(t.args[1], inner, item);
                auto entry = widenValue(v.term, v.type, item);
                if (v.valid) entry = "Binding.guardValue " ~ paren(v.valid) ~ " " ~ paren(entry);
                return Operand("Sym.tabulate " ~ binder ~ entry ~ ")", target, a.valid);
            }
            auto vec = cast(VectorTy)shape(a.type);
            auto fields = vec ? vec.isTupleTy : null;
            auto size = fields ? text("some (", fields.length, " : ℕ)") : "rowLength " ~ paren(a.term);
            if (t.op == "length") return Operand(size, ℕt(), a.valid);
            if (t.args.length != 2) throw unsupported(call);
            auto b = valueOf(t.args[1], scope_);
            auto valid = both(a.valid, b.valid);
            if (t.op == "get") {
                auto item = fields ? vec.next : rowElement(a.type);
                if (!item) throw unsupported(call);
                auto i = paren(castValue(b.term, b.type, ℕt()));
                auto n = paren(size);
                auto access = paren(a.term) ~ " " ~ i;
                auto test = "Functions.ltN.apply " ~ i ~ " " ~ n;
                if (!isNumericTy(item)) return Operand((fields ? "Tensor.getValue " : "lookupRow ") ~ access, item,
                    both(valid, test));
                auto zero = item is Bool() ? "some false" : item is ℝ() ? "some ((0 : ℤ) : ℝ)" :
                    "some (0 : " ~ carrier(item) ~ ")";
                auto entry = fields ? "RowChoice.select " ~ paren(test) ~ " (Tensor.getValue " ~ access ~ ") " ~ paren(zero)
                    : "Sym.entry " ~ paren(zero) ~ " " ~ access;
                return Operand(entry, item, both(valid, "Sym.accessible " ~ n ~ " " ~ i));
            }
            auto op = t.op == "+" ? "addR" : t.op == "-" ? "subR" : t.op == "*" ? "mulR" :
                t.op == "^" ? "Functions.powerR.apply" : null;
            auto x = paren(asReal(a)), y = paren(asReal(b));
            if (op) return Operand(op ~ " " ~ x ~ " " ~ y, ℝ(), valid);
            if (t.op == "=" || t.op == "!=") {
                auto eq = "eqR " ~ x ~ " " ~ y;
                return Operand(t.op == "=" ? eq : "Value.not " ~ paren(eq), Bool(), valid);
            }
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
            return Operand(op ~ arguments, null, both(c.valid, x.valid));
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
                p.valid = both(p.valid, axis.valid);
            }
            if (asValue) return p.valid ? null : term;
            auto d = point(term);
            return p.valid ? "Sym.domain " ~ paren(p.valid) ~ " " ~ paren(d) : d;
        }
        return collect(1);
    }
}
