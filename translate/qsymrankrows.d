module qsymrankrows;

import ast.declaration, ast.expression, ast.type;
import qsyminspection : toss, primitive;
import qsymobserve : unscopedStatement;
import qsym.inspection : BinaryOrbit;
import qsym.number : Rational;
import std.conv : text;

// Reify just the finite part of a callback. Its reading depends on support,
// not the values of the atoms. A missing marker (rejection) is not a fault.
private struct Leaf {
    string value;
    bool fault;
    bool valid() const { return fault || value.length; }
    string lean() const {
        if (fault) return "none";
        return "(some " ~ atom() ~ ")";
    }
    string atom() const {
        if (value=="0") return "(RankedRows.value 0)";
        if (value=="1") return "(RankedRows.value ((1 : ℤ) : ℝ))";
        return text("(RankedRows.natural ",value,")");
    }
    string marker() const @safe {
        if (fault) return "zeroD(ℝ)";
        auto x = value=="0" ? "[false]" : value=="1" ? "[true]" : "(" ~ value ~ ":ℕ)";
        return "δ((" ~ x ~ ":ℝ))";
    }
    string term() const @safe {
        return "δ(" ~ marker() ~ ")";
    }
}

private Leaf leaf(Expression[] seq) {
    if (!seq.length) return Leaf.init;
    auto stmt = unscopedStatement(seq[0]);
    if (auto r = cast(ReturnExp)stmt) {
        if (auto l = cast(LiteralExp)r.e)
            if (auto n = l.asIntegerConstant())
                if (n.get()>=0) return Leaf(text(n.get()));
    }
    if (auto check = cast(AssertExp)stmt)
        if (auto l = cast(LiteralExp)check.e)
            if (auto n = l.asIntegerConstant())
                if (n.get()==0) return Leaf(null,true);
    return Leaf.init;
}

private struct Event {
    string tree;
    bool reads, fails;
    string mass, errors;
    bool possible(bool previous) const @safe { return fails || reads && previous; }
}

struct Rows {
    private Event event;
    private bool equal, array;
    private Leaf yes, no;
    private BinaryOrbit!Leaf orbit;

    private bool external;
    bool valid() { return external || orbit.base.valid; }
    string term(string arg) {
        if (external) {
            import std.string : replace;
            auto mass = event.mass.replace("@law@",arg ~ "(())");
            auto errors = event.errors.replace("@law@",arg ~ "(())");
            return text("δ(if ",mass,"≠0 then (if ",errors,"≠0 then ",
                (equal ? no : yes).marker," else ",(equal ? yes : no).marker,") else zeroD(ℝ))");
        }
        auto n = array ? "get(" ~ arg ~ ",0)" : arg;
        if (orbit.skipBase) return orbit.render(n, (Leaf v) => v.term());
        return "δ(" ~ orbit.render(n, (Leaf v) => v.marker()) ~ ")";
    }
    string proof(Expression input, bool presentation) {
        import qsymleansource : checkedParameterType, checkedCarrier;
        auto arg = presentation ? "arg" : array || external ? "(γ " ~ checkedParameterType(input) ~ " 0)" : "(ξ.natural 0)";
        auto test = text("⟨",event.tree,", ",equal,", ",yes.lean,", ",no.lean,"⟩");
        if (external)
            return "RankedRows.Test.openRow (α := ℝ) " ~ test ~ " (" ~ arg ~ " ())";
        auto descent = array ?
            "(RankedRows.suffix ℝ (fun (xs : " ~ checkedCarrier(input) ~ ") first size => Fin.cases (fun i => " ~
            "RowChoice.restrict (Functions.ltN.apply (some i) size) " ~
            "(readEntry (some xs) (addN first (some i)))) Fin.elim0))" :
            "(RankedRows.counter ℝ)";
        string justify(bool used) { return used ? "fun _ => rfl" : "fun e => Bool.noConfusion e"; }
        return text("RankedRows.solve ",descent,"\n    ",test,"\n    ⟨",
            orbit.base.lean,", ",orbit.odd.lean,", ",orbit.positiveEven.lean,", ",orbit.skipBase,", ",orbit.flat,
            "⟩\n    ⟨rfl, rfl, rfl, ",justify(orbit.skipBase),", ",justify(orbit.flat),"⟩ ",arg);
    }
}

private bool named(Expression e, Declaration d) {
    auto id = cast(Identifier)e;
    return id && id.meaning && id.meaning.canonicalSource is d.canonicalSource;
}
private bool literal(Expression e, int n) {
    auto l = cast(LiteralExp)e;
    if (!l) return false;
    auto v = l.asIntegerConstant();
    return v && v.get()==n;
}

Rows rankRows(FunctionDef fd) {
    import astopt : noCheck;
    if (noCheck || fd.context) return Rows.init;
    if (!fd.body_ || fd.isTuple || fd.params.length!=1 || fd.ret !is ℝ() ||
        fd.body_.s.length<2 || fd.isSquare) return Rows.init;
    auto param = fd.params[0];
    bool array = cast(ArrayTy)param.vtype !is null;
    auto arrow = cast(FunTy)param.vtype;
    bool external = arrow && arrow.dom is unit && arrow.cod is ℝ();
    if (!array && !external && param.vtype !is ℕt()) return Rows.init;
    bool rank(Expression e) {
        if (!array) return named(e,param);
        auto f = cast(FieldExp)e;
        return f && f.f.name=="length" && !f.f.meaning && named(f.e,param);
    }
    bool read(Expression e) {
        while (auto let = cast(LetExp)e) {
            e = let.isForward(true);
            if (!e) return false;
        }
        auto c = cast(CallExp)e;
        if (!c || c.isSquare || c.argumentsFirst) return false;
        if (external) {
            auto args = cast(TupleExp)c.arg;
            return args && !args.e.length && named(c.e,param);
        }
        if (!named(c.e,fd)) return false;
        auto arg = c.arg;
        while (auto let = cast(LetExp)arg) {
            arg = let.isForward(true);
            if (!arg) return false;
        }
        if (array) {
            auto s = cast(SliceExp)arg;
            return s && named(s.e,param) && literal(s.l,1) && rank(s.r);
        }
        auto d = cast(NSubExp)arg;
        return d && rank(d.e1) && literal(d.e2,1);
    }
    uint budget = 256;
    Event visit(Expression[] seq) {
        if (!seq.length || !budget) return Event.init;
        --budget;
        auto stmt = unscopedStatement(seq[0]);
        if (auto r = cast(ReturnExp)stmt) if (read(r.e)) return Event(".read",true,false,
            "massD(@law@)","massD(weightD(λ(m:Distribution(ℝ)).([massD(m)=0]:ℝ),@law@))");
        auto v = leaf(seq);
        if (v.valid) return Event(v.fault ? ".fail" : "(.leaf " ~ v.atom ~ ")",false,v.fault,"(1:ℝ)",v.fault?"(1:ℝ)":"(0:ℝ)");
        auto choice = cast(IteExp)stmt;
        Rational p;
        if (!choice || !toss(choice.cond,p)) return Event.init;
        auto tail = seq[1..$];
        auto a = visit(choice.then ? choice.then.s ~ tail : tail);
        auto b = visit(choice.othw ? choice.othw.s ~ tail : tail);
        if (!a.tree || !b.tree) return Event.init;
        string mix(string y,string n) {
            return text("((1-(",p,":ℝ))·",n,"+(",p,":ℝ)·",y,")");
        }
        return Event(text("(.coin (",p,") (of_decide_eq_true rfl) ",a.tree," ",b.tree,")"),
                     a.reads || b.reads,a.fails || b.fails,mix(a.mass,b.mass),mix(a.errors,b.errors));
    }
    auto seq = fd.body_.s;
    Leaf start;
    if (!external) {
        auto base = cast(IteExp)unscopedStatement(seq[0]);
        if (!base || (base.othw && base.othw.s.length) || !base.then) return Rows.init;
        auto guard = cast(EqExp)base.cond;
        if (!guard || !rank(guard.e1) || !literal(guard.e2,0)) return Rows.init;
        start = leaf(base.then.s);
        if (!start.valid) return Rows.init;
        seq = seq[1..$];
    }
    if (seq.length < 2) return Rows.init;
    auto def = cast(DefineExp)unscopedStatement(seq[0]);
    auto choice = cast(IteExp)unscopedStatement(seq[1]);
    if (!def || !choice) return Rows.init;
    auto id = cast(Identifier)def.e1;
    auto guardP = cast(ABinaryExp)choice.cond;
    bool equal = cast(EqExp)guardP !is null;
    if (!id || !id.meaning || (!equal && !cast(NeqExp)guardP) ||
        !named(guardP.e1,id.meaning) || !literal(guardP.e2,0)) return Rows.init;
    auto err = primitive(def.e2,"errorPr");
    auto infer = err ? primitive(err.arg,"infer") : null;
    auto fn = infer ? cast(LambdaExp)infer.arg : null;
    if (!fn || fn.fd.params.length || !fn.fd.body_) return Rows.init;
    auto event = visit(fn.fd.body_.s);
    auto tail = seq[2..$];
    auto yes = leaf(choice.then ? choice.then.s ~ tail : tail);
    auto no = leaf(choice.othw ? choice.othw.s ~ tail : tail);
    if (!event.reads || !yes.valid || !no.valid) return Rows.init;
    if (external) return Rows(event,equal,false,yes,no,BinaryOrbit!Leaf.init,true);
    auto orbit = BinaryOrbit!Leaf.solve(start, (Leaf x) => event.possible(x.fault)==equal ? no : yes);
    return Rows(event,equal,array,yes,no,orbit);
}
