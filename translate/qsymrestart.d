// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymrestart;

import ast.declaration, ast.expression, ast.type;
import ast.semantic_ : BuiltIn, isBuiltInCall, isPreludeCall;
import qsym.number : Rational;
import qsym.restart : Bound, Stops, Readings;
import qsymfresh : number;
import qsymobserve : unscopedStatement;
import std.array : join;
import std.conv : text;

// Read checked bindings, including versions produced at a loop exit.
// The only live input of a visit is its counter. No sample or query is
// allowed in the bounds, the stride or the probability expression.
private bool refers(Expression e, Identifier v) {
    auto id=cast(Identifier)e;
    if(!id || !id.meaning || !v || !v.meaning) return false;
    foreach(d; id.meaning.derivedSequence)
        if(d.canonicalSource is v.meaning.canonicalSource) return true;
    return false;
}

private Expression literal(Expression e) {
    if(auto id=cast(Identifier)e) return id.getInitializer();
    return e;
}

private Bound constant(Expression e) {
    auto l=cast(LiteralExp)literal(e);
    if(!l) return Bound.init;
    auto n=l.asIntegerConstant();
    if(!n || n.get()<0 || n.get()>long.max) return Bound.init;
    auto t=text(n.get());
    return Bound(t,t,n.get().toLong());
}

private struct Site {
    Stops law;
    bool conditional, negated;
    string[] names;
    string binders, args;
    Bound[Declaration] fixed;

    Bound bound(Expression e) {
        if(auto id=cast(Identifier)e) if(id.meaning)
            if(auto value=id.meaning.canonicalSource in fixed) return *value;
        return constant(e);
    }

    bool guard(Expression test, Identifier flag, Identifier counter) {
        auto and=cast(AndThenExp)test;
        if(!and) return false;
        auto check=refers(and.e1,flag) ? and.e2 : refers(and.e2,flag) ? and.e1 : null;
        if(auto lt=cast(LtExp)check) {
            if(!refers(lt.e1,counter)) return false;
            law.cap=bound(lt.e2);
        } else if(auto gt=cast(GtExp)check) {
            if(!refers(gt.e2,counter)) return false;
            law.cap=bound(gt.e1);
        } else return false;
        return law.cap.valid;
    }

    bool advance(Expression stmt, Identifier counter) {
        Expression step;
        if(auto a=cast(AddAssignExp)stmt) {
            if(!refers(a.e1,counter)) return false;
            step=a.e2;
        } else if(auto a=cast(AssignExp)stmt) {
            auto sum=cast(AddExp)withoutForwarding(a.e2);
            if(!refers(a.e1,counter) || !sum) return false;
            if(refers(sum.e1,counter)) step=sum.e2;
            else if(refers(sum.e2,counter)) step=sum.e1;
        }
        law.stride=bound(step).literal;
        return law.stride>0;
    }

    bool trial(Expression stmt, Identifier flag) {
        auto a=cast(AssignExp)stmt;
        if(!a || !refers(a.e1,flag)) return false;
        auto call=cast(CallExp)withoutForwarding(a.e2);
        auto name=isPreludeCall(call);
        if(name!="flip" && name!="bernoulli") return false;
        auto q=literal(call.arg);
        return q && number(q,law.keep) && law.keep>=Rational(0) && law.keep<=Rational(1);
    }

    bool append(Expression stmt, Identifier row, Identifier flag) {
        Expression rhs;
        if(auto a=cast(CatAssignExp)stmt) {
            if(!refers(a.e1,row)) return false;
            rhs=a.e2;
        } else if(auto a=cast(AssignExp)stmt) {
            auto pair=cast(CatExp)withoutForwarding(a.e2);
            if(!refers(a.e1,row) || !pair || !refers(pair.e1,row)) return false;
            rhs=pair.e2;
        }
        auto tail=cast(VectorExp)rhs;
        if(!tail || tail.e.length!=1) return false;
        auto read=cast(CallExp)withoutForwarding(tail.e[0]);
        if(!read || isBuiltInCall(read)!=BuiltIn.Expectation) return false;
        auto arg=withoutForwarding(read.arg);
        if(auto choice=cast(IteExp)arg) {
            auto yes=choice.then, no=choice.othw;
            if(!yes || !no || yes.s.length!=1 || no.s.length!=1) return false;
            law.hi=bound(unscopedStatement(yes.s[0])).literal;
            law.lo=bound(unscopedStatement(no.s[0])).literal;
            if(law.hi<0 || law.lo<0) return false;
            conditional=true;
            arg=choice.cond;
        }
        if(auto neg=cast(UNotExp)arg) {
            import std.algorithm : swap;
            swap(law.lo,law.hi);
            negated=true;
            arg=neg.e;
        }
        return refers(arg,flag);
    }

    bool read(FunctionDef fd) {
        auto type=cast(ArrayTy)fd.ret;
        if(!type || isNumericTy(type.next)!=NumericType.ℝ || !fd.body_) return false;
        auto seq=fd.body_.s;
        if(seq.length<4) return false;
        auto ret=cast(ReturnExp)unscopedStatement(seq[$-1]);
        auto loop=unscopedStatement(seq[$-2]);
        if(!ret || !(cast(ForExp)loop || cast(RepeatExp)loop)) return false;
        foreach(i,p; fd.params) {
            if(isNumericTy(p.vtype)!=NumericType.ℕt) return false;
            auto arg=text("arg",i);
            names~=p.getName;
            binders~=" (" ~ arg ~ " : ℕ)";
            args~=" " ~ arg;
            fixed[p.canonicalSource]=Bound(p.getName,arg);
        }
        Identifier row,counter;
        Identifier[] vars;
        foreach(stmt; seq[0..$-2]) {
            auto def=cast(DefineExp)unscopedStatement(stmt);
            auto id=def ? cast(Identifier)def.e1 : null;
            if(!id || !id.meaning) return false;
            if(auto arr=cast(VectorExp)def.e2) {
                if(row || arr.e.length) return false;
                row=id;
            } else {
                auto seed=bound(def.e2);
                if(!seed.valid) return false;
                fixed[id.meaning.canonicalSource]=seed;
                vars~=id;
            }
        }
        if(!row || !ret.e || !refers(withoutForwarding(ret.e),row)) return false;
        CompoundExp body;
        if(auto f=cast(ForExp)loop) {
            auto range=f.aggr.isRange;
            if(!range || range.step || range.leftExclusive || !range.rightExclusive ||
                bound(range.left).literal!=0) return false;
            law.times=bound(range.right);
            body=f.bdy;
        } else {
            auto r=cast(RepeatExp)loop;
            law.times=bound(r.num);
            body=r.bdy;
        }
        if(!law.times.valid || body.s.length!=3) return false;
        auto init=cast(DefineExp)unscopedStatement(body.s[0]);
        auto flag=init ? cast(Identifier)init.e1 : null;
        if(!flag || bound(init.e2).literal!=1) return false;
        auto w=cast(WhileExp)unscopedStatement(body.s[1]);
        if(!w || w.bdy.s.length!=2) return false;
        auto a=unscopedStatement(w.bdy.s[0]), b=unscopedStatement(w.bdy.s[1]);
        if(!trial(a,flag)) {
            if(!trial(b,flag)) return false;
            b=a;
        }
        auto update=cast(AAssignExp)b;
        if(!update) return false;
        foreach(id;vars) if(refers(update.e1,id)) counter=id;
        if(!counter) return false;
        auto d=counter.meaning.canonicalSource;
        law.initial=fixed[d];
        // No use of the changing counter as a stationary parameter.
        fixed.remove(d);
        return advance(b,counter) && guard(w.cond,flag,counter) &&
            append(unscopedStatement(body.s[2]),row,flag);
    }

    string exportSource(Readings answer,bool expectation,bool error,bool success) {
        auto p=law.odds;
        auto valid="(valid " ~ law.weights ~ " (of_decide_eq_true rfl))";
        auto cap=law.cap.term, x=law.initial.term, times=law.times.term;
        auto point=text(" (pack ((result",args,").map Rat.cast))");
        auto call=text(" ",p," ",valid," reward ");
        auto test=negated?"(!b)":"b";
        string payoff=text("ret (bitReal (some ",test,"))");
        string moments=negated?"(Restart.bit true) (Restart.bit false)":"(Restart.bit false) (Restart.bit true)";
        if(conditional) {
            payoff=text("branch (some ",test,") (ret (some ((",negated?law.lo:law.hi,
                " : ℕ) : ℝ))) (ret (some ((",negated?law.hi:law.lo," : ℕ) : ℝ)))");
            moments=text("(natural ",law.lo,") (natural ",law.hi,")");
        }
        return import("model/PSI.lean") ~ "\n" ~ import("model/PSIRecursion.lean") ~ "\n" ~
            import("model/PSIRestart.lean") ~ text(
            "\ndef reward (b : Bool) := ",payoff,"\n",
            "def source",binders," := appendReadings ",cap," ",law.stride,call,x," ",times," (0,",x,",[])\n",
            "theorem sourceSound",binders," : At (source",args,").run\n",
            "    (pack ((answers ",law.formula,").map Rat.cast)) :=\n",
            "  readings ",cap," ",law.stride," (of_decide_eq_true rfl)",call,law.rewards,"\n",
            "    ",moments," ",
            x," ",times,"\n#qsym_check_axioms sourceSound\n",
            "def result",binders," : List ℚ := ",answer.result,"\n",
            "theorem printed",binders," : answers ",law.formula," = result",args," :=\n  ",answer.equality,"\n",
            "theorem atResult",binders," : At (source",args,").run",point," :=\n",
            "  At.result (sourceSound",args,") (congrArg (fun xs : List ℚ => pack (xs.map Rat.cast)) (printed",args,"))\n",
            error ? text("theorem reported",binders," : errorPr (draw (source",args,")).run = some 0 :=\n",
                "  (atResult",args,").noError\n") :
            success ? text("theorem reported",binders," : At (successes (draw (source",args,"))).run",point," :=\n",
                "  Eq.mpr (congrArg (fun d => At d",point,") (atResult",args,").success) (atResult",args,")\n") :
            text("theorem reported",binders," (t : Row → Option ℝ) :\n",
                "    (source",args,").run.bind (fun m => integrate m t) = t",point," :=\n",
                "  (atResult",args,").probes t\n"),
            "#qsym_check_axioms reported\n",
            expectation ? text("theorem expected",binders," (i : ℕ) :\n",
                "    Value.mul ((source",args,").run.bind fun m => integrate m (fun r => r.2 0 i))\n",
                "      (Value.inv (massValue (source",args,").run)) = ((result",args,").map Rat.cast)[i]? :=\n",
                "  (atResult",args,").average (fun r => r.2 0 i)\n#qsym_check_axioms expected\n") : "",
            "end\nend QSym.PSIProof\n");
    }
}

string restartView(FunctionDef fd,bool raw,bool expectation,bool error,bool success,string path) {
    Site site;
    if(!site.read(fd)) return null;
    auto answer=site.law.solve(site.names);
    if(path.length) {
        import qsymlean : checkAndWrite;
        checkAndWrite(path,site.exportSource(answer,expectation,error,success));
    }
    if(error) return "0";
    auto axis=fd.retNames.join(",");
    auto label=axis ~ (site.names.length?"|" ~ site.names.join(","):"");
    auto row=answer.row;
    import std.algorithm : canFind;
    if(!row.canFind(" for ")) row="(" ~ row[1..$-1] ~ (site.law.times.literal==1?",":"") ~ ")";
    if(expectation) return (raw?"":"𝔼[" ~ label ~ "] = ") ~ row;
    auto atom=row[0]=='(' ? "δ" ~ row : "δ(" ~ row ~ ")";
    if(success) return atom;
    return (raw?"":"p[" ~ label ~ "] = ") ~ atom ~ "[" ~ axis ~ "]";
}
