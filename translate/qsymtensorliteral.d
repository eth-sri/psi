// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymtensorliteral;

import qsymsample : SampleLiteral;
import qsym.lexer : Lexer, Token, TokenKind;
import std.algorithm : canFind;
import std.array : replace;
import std.exception : enforce;
import std.string : startsWith;

// The finite-index fragment of sym literals. Parse the binders before lowering:
// bound indices may shadow parameters and a nested sum has its own index.
class IndexedTerm {
    string op, name;
    IndexedTerm[] args;
    this(string op, string name, IndexedTerm[] args = []) @safe {
        this.op = op; this.name = name; this.args = args;
    }
    // An Iverson product in sym binds predicates as a group, independently
    // of the order or association in which factors were written.
    void partition(ref IndexedTerm[] guards, ref IndexedTerm[] factors) {
        if (op == "*") foreach (x; args) x.partition(guards, factors);
        else if (op == "iverson") guards ~= this;
        else factors ~= this;
    }
    bool hasFreeIndex(string index) @safe {
        if (op == "var") return name == index;
        if (op == "sum" || op == "tabulate")
            return args[0].hasFreeIndex(index) || (name != index && args[1].hasFreeIndex(index));
        foreach (a; args) if (a.hasFreeIndex(index)) return true;
        return false;
    }
}

struct Reader {
    Lexer lexer;
    Token current;
    bool hasPrimitive;
    this(string body) { lexer = Lexer(body.replace("↦", "=>")); current = lexer.next(); }
    void take(string expected) {
        enforce(current.text == expected, "expected '" ~ expected ~ "' in indexed sampleFrom literal, got '" ~ current.text ~ "'");
        current = lexer.next();
    }
    string name() {
        enforce(current.kind == TokenKind.identifier, "expected a name in indexed sampleFrom literal");
        auto result = current.text; take(result); return result;
    }

    // DGaussInt in sym is a single unary operator. Its printed differential
    // is local to the operator, so it can never capture the argument.
    bool gaussianPrimitive() {
        if (current.text != "(") return false;
        auto look = this;
        foreach (op; ["(", "d", "/", "dx", ")", "-1", "[", "e", "^", "(", "-", "x", "2", ")", "]"]) {
            if (look.current.text != op ||
                (op == "-1" || op == "2") && look.current.kind != TokenKind.power) return false;
            look.take(op);
        }
        if (look.current.text != "(") return false;
        this = look;
        hasPrimitive = true;
        return true;
    }

    IndexedTerm primary() {
        auto token = current;
        IndexedTerm term;
        if (token.kind == TokenKind.integer) { take(token.text); term = new IndexedTerm("number", token.text); }
        else if (token.kind == TokenKind.identifier) term = new IndexedTerm("var", name());
        else if (gaussianPrimitive()) {
            take("(");
            term = new IndexedTerm("gaussianPrimitive", "", [comparison()]);
            take(")");
        }
        else if (token.text == "(") { take("("); term = comparison(); take(")"); }
        else if (token.text == "[") {
            take("[");
            auto body = comparison();
            if (current.text == "=>") {
                enforce(body.op == "var", "expected a tabulation index before ↦");
                take("=>");
                auto entry = comparison(); take("]"); take("(");
                auto length = comparison(); take(")");
                term = new IndexedTerm("tabulate", body.name, [length, entry]);
            } else { take("]"); term = new IndexedTerm("iverson", "", [body]); }
        } else if (token.text == "∑") {
            take("∑");
            auto binder = name();
            enforce(binder.startsWith("_") && binder.length > 1, "expected a subscript binder after ∑");
            binder = binder[1..$];
            take("["); take("0"); take("<="); take(binder); take("]");
            if (current.text == "*") take("*");
            take("["); take(binder); take("<");
            auto length = addition(); take("]");
            enforce(!length.hasFreeIndex(binder), "a finite sum bound must be independent of its index");
            if (current.text == "*") take("*");
            term = new IndexedTerm("sum", binder, [length, product()]);
        } else throw new Exception("unsupported indexed sampleFrom operand '" ~ token.text ~ "'");
        while (current.text == "@" || current.text == ".") {
            if (current.text == ".") {
                take("."); take("length"); term = new IndexedTerm("length", "", [term]);
            } else {
                take("@"); take("["); auto index = comparison(); take("]");
                term = new IndexedTerm("get", "", [term, index]);
            }
        }
        return term;
    }
    IndexedTerm factor() {
        if (current.text == "-") { take("-"); return new IndexedTerm("neg", "", [factor()]); }
        auto term = primary();
        if (current.text == "^") { take("^"); return new IndexedTerm("^", "", [term, factor()]); }
        return term;
    }
    IndexedTerm product() {
        auto term = factor();
        while (current.text == "*") { take("*"); term = new IndexedTerm("*", "", [term, factor()]); }
        return term;
    }
    IndexedTerm addition() {
        auto term = product();
        while (current.text == "+" || current.text == "-") {
            auto op = current.text; take(op); term = new IndexedTerm(op, "", [term, product()]);
        }
        return term;
    }
    IndexedTerm comparison() {
        auto term = addition();
        if (["=", "!=", "<", "<=", ">", ">="].canFind(current.text)) {
            auto op = current.text; take(op); term = new IndexedTerm(op, "", [term, addition()]);
        }
        return term;
    }
}

// A first moment inside d/dx uses its own coordinate, sample and case
// binders. Only the external callback and point refer to kernel formals.
// Resolve these references before generating fresh qsym or Lean names.
struct MomentDerivative {
    size_t callback, point;
    bool checked;
}

MomentDerivative* momentDerivative(SampleLiteral spec) {
    if (spec.results.length != 1 || !spec.body.startsWith("δ")) return null;
    auto r = Reader(spec.body);
    if (r.current.text != "δ") return null;
    r.take("δ");
    if (r.current.text != "(") return null;
    r.take("(");
    if (r.current.text != "d") return null;
    r.take("d");
    if (r.current.text != "/") return null;
    r.take("/");
    if (!r.current.text.startsWith("d")) return null;
    auto variable() {
        auto name = r.name();
        enforce(name.startsWith("d"), "expected a differential");
        return name.length == 1 ? r.name() : name[1..$];
    }
    auto x = variable();
    if (r.current.text != "[") return null;
    r.take("[");
    bool parens = r.current.text == "(";
    if (parens) r.take("(");
    r.take("∫");
    auto y = variable();
    auto f = r.name();
    enforce(y != x && f != x && f != y, "shadowed moment binder");
    r.take("("); r.take(x); r.take(")"); r.take("["); r.take(y); r.take("]"); r.take("*");
    bool grouped = r.current.text == "(";
    if (grouped) r.take("(");
    bool checked = r.current.text == "case";
    if (checked) {
        r.take("case"); r.take("("); r.take(y); r.take(")"); r.take("{");
        r.take("val"); r.take("("); auto v = r.name(); r.take(")"); r.take("=>"); r.take(v);
        r.take(";"); r.take("⊥"); r.take("=>"); r.take("0"); r.take("}");
    } else r.take(y);
    if (grouped) r.take(")");
    if (parens) r.take(")");
    r.take("]"); r.take("("); auto p = r.name(); r.take(")"); r.take(")");
    r.take("["); r.take(spec.results[0]); r.take("]"); r.take("");
    size_t formal(string name) {
        foreach (i, parameter; spec.parameters) if (name == parameter) return i;
        throw new Exception("unbound moment parameter " ~ name);
    }
    return new MomentDerivative(formal(f),formal(p),checked);
}

// A legacy Dirac coordinate may be a composition of translations and
// reflections. These are changes of coordinates with unit absolute Jacobian.
// Do not give arbitrary constraints or scaled axes the semantics of a draw.
struct PointLiteral {
    IndexedTerm point, axis;
    bool indexed;

    bool identity(string output) { return axis.op == "var" && axis.name == output; }
}

PointLiteral pointLiteral(SampleLiteral spec) {
    import std.regex : matchFirst, ctRegex;
    if (spec.results.length != 1) return PointLiteral.init;
    bool indexed = spec.body.canFind("↦") || !spec.body.matchFirst(ctRegex!r"@\s*\[").empty;
    import qsymjoint : kernelBody;
    auto body = spec.body.startsWith("delta") ? kernelBody(spec) : spec.body;
    if (!indexed && !body.startsWith("δ")) return PointLiteral.init;
    // Ordinary qsym kernels have a richer grammar. Leave them to qsym unless
    // the complete body is a sym point with a nontrivial coordinate.
    try {
        auto reader = Reader(body);
        reader.take("δ"); reader.take("(");
        auto point = reader.comparison(); reader.take(")"); reader.take("[");
        auto axis = reader.comparison(); reader.take("]"); reader.take("");
        auto literal = PointLiteral(point, axis, indexed);
        if (indexed || reader.hasPrimitive || !literal.identity(spec.results[0])) return literal;
    } catch (Exception e) {
        if (indexed) throw e;
    }
    return PointLiteral.init;
}

mixin template QTensorLiterals() {
    import qsymsample : SampleLiteral;
    import qsymtensorliteral : IndexedTerm, PointLiteral, pointLiteral;
    import std.algorithm : canFind;
    import std.exception : enforce;
    import ast.expression : Expression;
    import ast.type : ArrayTy, Bool, VectorTy, isNumericTy, isSubtype, ℕt, ℝ;
    import std.conv : text;

    private string indexedAtom(SampleLiteral spec, PointLiteral literal, Expression[] types, string[] values, Expression result, Env env) {
        struct Value { string term; Expression type; string valid; }
        string all(string[] conditions...) {
            import std.algorithm : filter;
            import std.array : array, join;
            return conditions.filter!(x => x.length).array.join("∧");
        }
        string every(string i, string n, string valid) {
            return valid ? "(∑(" ~ i ~ ":ℕ). [" ~ i ~ "<" ~ n ~ "]·[not(" ~ valid ~ ")])=0" : null;
        }
        Value[string] params;
        foreach (i, name; spec.parameters) params[name] = Value(values[i], types[i]);
        Value render(IndexedTerm node, Value[string] scope_, Expression target = null) {
            if (node.op == "var") {
                auto v = node.name in scope_;
                if (v) return *v;
                // As in an ordinary kernel, a free scalar is external. Indexed
                // expressions must still reject unresolved or escaped indices.
                enforce(!literal.indexed, "free variable in indexed sampleFrom literal: " ~ node.name);
                enforce(node.name != spec.results[0], "a Dirac location cannot depend on its output");
                if (node.name == "π" || node.name == "pi" || node.name == "e") return Value(node.name, ℝ());
                return Value(literalParameter(node.name), ℝ());
            }
            if (node.op == "number") return Value("(" ~ node.name ~ ":ℕ)", ℕt());
            if (node.op == "*") {
                // sym's product collects Iverson factors. A false predicate
                // masks the other factors, including an invalid lookup.
                IndexedTerm[] guards, factors;
                node.partition(guards, factors);
                if (guards.length) {
                    string[] falseGuards;
                    string valid, product = "(1:ℝ)";
                    foreach (g; guards) {
                        auto p = render(g, scope_);
                        auto predicate = p.valid ? "guard(" ~ p.valid ~ "," ~ p.term ~ ")" : p.term;
                        falseGuards ~= "holds(not(" ~ predicate ~ "))";
                        valid = all(valid, "holds(" ~ predicate ~ ")");
                    }
                    foreach (f; factors) {
                        auto v = render(f, scope_);
                        product = "(" ~ product ~ "*" ~ coerceValue(v.term, v.type, ℝ(), env) ~ ")";
                        valid = all(valid, v.valid);
                    }
                    import std.array : join;
                    auto off = "(" ~ falseGuards.join("∨") ~ ")";
                    return Value("(if " ~ off ~ " then (0:ℝ) else " ~ product ~ ")", ℝ(),
                                 valid ? "(" ~ off ~ "∨(" ~ valid ~ "))" : null);
                }
            }
            if (node.op == "^" && node.args[0].op == "var" && node.args[0].name == "e" && "e" !in scope_) {
                auto v = render(node.args[1], scope_);
                return Value("exp(" ~ coerceValue(v.term, v.type, ℝ(), env) ~ ")", ℝ(), v.valid);
            }
            auto first = render(node.args[0], scope_);
            if (node.op == "gaussianPrimitive") {
                auto x = fresh(), end = coerceValue(first.term, first.type, ℝ(), env);
                auto weight = "λ(" ~ x ~ ":ℝ).[" ~ x ~ "≤" ~ end ~ "]·exp(-" ~ x ~ "^2)";
                return Value("massD(weightD(" ~ weight ~ ",lebesgueD()))", ℝ(), first.valid);
            }
            if (node.op == "neg")
                return Value("(-(" ~ coerceValue(first.term, first.type, ℝ(), env) ~ "))", ℝ(), first.valid);
            if (node.op == "iverson") {
                enforce(first.type is Bool(), "Iverson brackets in indexed sampleFrom require a predicate");
                return first;
            }
            if (node.op == "sum" || node.op == "tabulate") {
                enforce(isSubtype(first.type, ℕt()), "indexed sampleFrom length must be natural");
                auto n = coerceValue(first.term, first.type, ℕt(), env);
                auto index = fresh();
                auto inner = scope_.dup;
                inner[node.name] = Value(index, ℕt());
                if (node.op == "sum") {
                    auto element = render(node.args[1], inner);
                    auto body = coerceValue(element.term, element.type, ℝ(), env);
                    return Value("(∑(" ~ index ~ ":ℕ). [" ~ index ~ "<" ~ n ~ "]·(" ~ body ~ "))",
                                 ℝ(), all(first.valid, every(index, n, element.valid)));
                }
                auto array = cast(ArrayTy)target;
                auto vector = cast(VectorTy)target;
                enforce(array || vector, "indexed sampleFrom tabulation needs an array or vector result type");
                auto elem = array ? array.next : vector.next;
                Value item(string i) {
                    inner[node.name] = Value(i, ℕt());
                    auto v = render(node.args[1], inner, elem);
                    return Value(coerceValue(v.term, v.type, elem, env), elem, v.valid);
                }
                if (array) {
                    auto v = item(index);
                    auto entry = v.valid ? "guard(" ~ v.valid ~ "," ~ v.term ~ ")" : v.term;
                    auto lookup = "(λ(" ~ index ~ ":ℕ).(if " ~ index ~ "<" ~ n ~ " then " ~ entry
                                ~ " else undefined(" ~ typeName(elem, env) ~ ")))";
                    return Value("(" ~ n ~ "," ~ lookup ~ ")", target, first.valid);
                }
                auto fields = tupleFields(vector, env);
                enforce(fields !is null, "indexed sampleFrom vector result requires a known dimension");
                string[] items;
                auto valid = all(first.valid, text("(", n, "=", fields.length, ")"));
                foreach (i; 0..fields.length) {
                    auto v = item(text("(", i, ":ℕ)"));
                    items ~= v.term;
                    valid = all(valid, v.valid);
                }
                return Value("(" ~ tupleValue(items) ~ ":" ~ typeName(target, env) ~ ")", target, valid);
            }
            if (node.op == "get" || node.op == "length") {
                auto array = cast(ArrayTy)first.type;
                auto vector = cast(VectorTy)first.type;
                enforce(array || vector, "indexed sampleFrom access needs a homogeneous array or vector");
                auto size = array ? arrayLength(first.term) : dimension(vector.num, env);
                if (node.op == "length") return Value(size, ℕt(), first.valid);
                auto i = render(node.args[1], scope_);
                enforce(isSubtype(i.type, ℕt()), "indexed sampleFrom access needs a natural index");
                auto index = coerceValue(i.term, i.type, ℕt(), env);
                auto elem = array ? array.next : vector.next;
                auto entry = array ? arrayEntry(first.term, index) : "get(" ~ first.term ~ "," ~ index ~ ")";
                auto inBounds = "(" ~ index ~ "<" ~ size ~ ")";
                if (isNumericTy(elem)) {
                    // sym DArray.staticSimplify materializes arrays shorter
                    // than 32 as tuples. DIndex's expansion for a tuple is a
                    // sum over matching coordinates and yields zero otherwise.
                    auto zero = elem is Bool() ? "false" : "(0:" ~ typeName(elem, env) ~ ")";
                    entry = "(if " ~ inBounds ~ " then " ~ entry ~ " else " ~ zero ~ ")";
                    inBounds = "(" ~ inBounds ~ "∨" ~ size ~ "<32)";
                }
                return Value(entry, elem, all(first.valid, i.valid, inBounds));
            }
            auto second = render(node.args[1], scope_);
            auto l = coerceValue(first.term, first.type, ℝ(), env);
            auto r = coerceValue(second.term, second.type, ℝ(), env);
            return Value("(" ~ l ~ node.op ~ r ~ ")", ["+", "-", "*", "^"].canFind(node.op) ? ℝ() : Bool(), all(first.valid, second.valid));
        }
        import qsym.realaxis : AxisOp, AxisNode, pullbackPoint;
        alias Node = AxisNode!IndexedTerm;
        auto output = spec.results[0];
        if (!literal.identity(output)) enforce(result is ℝ(), "translated sampleFrom coordinates require a real output");
        Node view(IndexedTerm t) {
            if (t.op == "var" && t.name == output) return Node(AxisOp.output);
            if (t.op == "neg") return Node(AxisOp.neg, t.args[0]);
            if (t.op == "+" || t.op == "-")
                return Node(t.op == "+" ? AxisOp.add : AxisOp.sub, t.args[0], t.args[1]);
            return Node(AxisOp.other);
        }
        IndexedTerm build(Node op) {
            if (op.op == AxisOp.neg) return new IndexedTerm("neg", "", [op.left]);
            return new IndexedTerm(op.op == AxisOp.add ? "+" : "-", "", [op.left, op.right]);
        }
        auto root = pullbackPoint(literal.point, literal.axis, &view, (IndexedTerm t) => t.hasFreeIndex(output), &build);
        auto v = render(root, params, result);
        auto atom = point(coerceValue(v.term, v.type, result, env));
        // A raw kernel has a partial domain. A tabulation records that
        // domain inside its lookup so unrequested entries are never forced.
        return v.valid ? "guard(" ~ v.valid ~ "," ~ atom ~ ")" : atom;
    }
}
