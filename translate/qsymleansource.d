// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleansource;

import ast.declaration, ast.expression, ast.type;
import ast.semantic_ : BuiltIn, isBuiltInCall, isPreludeCall, isOpAssignExp, typeForDecl;
import std.array : join, replace;
import std.conv : text;
import std.exception : enforce;

// This interpreter of the checked AST has no access to the translation, the
// simplifier, or their results. Each use of a PSI local refers to its Lean
// binder. Arithmetic returns partial values and sampling is call by value.
struct Source {
    string declarations;
    string run;
    bool continuous, recursive, countedLoop;
}

Source leanSource(FunctionDef fd, bool checked, bool success) {
    auto p = new SourceWriter;
    p.checked = checked;
    auto body = p.functionBody(fd);
    auto ty = p.carrier(fd.ret);
    auto value = checked ? "Checked " : "Program ";
    auto run = "source.run";
    if (checked && success) run = fd.ret is ℝ() ? "(successesReal source).run" : "(successes source).run";
    auto code = p.helpers ~ "noncomputable def source : " ~ value ~ ty ~ " :=\n  " ~ indent(body) ~ "\n";
    return Source(code,run,p.continuous,p.recursive,p.countedLoop);
}

private string indent(string s) { return s.replace("\n","\n  "); }
private string paren(string s) { return "(" ~ s ~ ")"; }

private final class SourceWriter {

    bool checked, continuous, recursive, countedLoop;
    string helpers;
    string[FunctionDef] functions;
    bool[FunctionDef] callsSelf;
    FunctionDef current;
    uint serial;
    uint budget = 4096;
    alias Locals = string[Declaration];
    alias Then = string delegate(string);
    alias Finish = string delegate(Locals);

    Exception unsupported(Expression e) {
        return new Exception(text("PSI source certificate does not yet support ",e.kind," (",typeid(e),") at ",e.loc,
            ". Use --lean-qsym for a translation-only certificate."));
    }
    void visit() { enforce(budget-- != 0, "PSI source certificate exceeds the expression size limit"); }

    // Quoted identifiers preserve Unicode and keywords without allowing a PSI
    // name to introduce syntax. Keep user variables separate from our binders.
    string local(string name,bool helper=false) {
        import std.string : indexOf;
        enforce(name.indexOf("«") < 0 && name.indexOf("»") < 0 && name.indexOf("\n") < 0 &&
                name.indexOf("\r") < 0, "unsupported Lean identifier");
        // Quoting a reserved word does not make the name fresh in Lean.
        // Prefix all user names so they cannot capture a semantic operator.
        return (helper?"«call_":"«psi_") ~ name ~ "»";
    }
    string fresh() { return text("draw",++serial); }

    // Use products up to the last run of equal carriers. The remaining
    // fields form one finite function, just like a fixed vector.
    size_t suffixStart(ITupleTy t) {
        if(t.length < 2 || cast(VectorTy)t) return 0;
        auto j=t.length-1;
        auto last=carrier(t[j]);
        while(j && carrier(t[j-1])==last) --j;
        return j;
    }
    string product(ITupleTy t, string[] values) {
        auto j=suffixStart(t);
        auto xs=text("fields ",values.length-j," [",values[j..$].join(", "),"]");
        foreach_reverse(v;values[0..j]) xs="consField " ~ paren(v) ~ " " ~ paren(xs);
        return xs;
    }
    string projection(ITupleTy t, string v, size_t i) {
        auto j=suffixStart(t);
        foreach(k;0..j) {
            if(k==i) return "Option.map Prod.fst " ~ paren(v);
            v="Option.map Prod.snd " ~ paren(v);
        }
        return text("fieldAt ",paren(v)," ",i-j);
    }
    string carrier(Expression t) {
        if(t is unit) return "Unit";
        if(auto fields=t.isTupleTy) {
            auto a=cast(VectorTy)t;
            if(!fields.length && !a) return "Unit";
            auto j=suffixStart(fields);
            auto ty=text("(Fields ",fields.length-j," ",carrier(a?a.next:fields[j]),")");
            foreach_reverse(i;0..j) ty=paren(carrier(fields[i]) ~ " × " ~ ty);
            return ty;
        }
        if(auto app=cast(CallExp)t) {
            import ast.semantic_ : isPreludeSymbol;
            if(app.isSquare && isPreludeSymbol(cast(Identifier)app.e)=="Distribution")
                return "(Distribution.D " ~ carrier(app.arg) ~ ")";
        }
        switch(isNumericTy(t)) {
            case NumericType.Bool: return "Bool";
            case NumericType.ℕt: return "ℕ";
            case NumericType.ℤt: return "ℤ";
            case NumericType.ℚt: return "ℚ";
            case NumericType.ℝ: return "ℝ";
            default: throw unsupported(t);
        }
    }
    string castValue(string v, Expression from, Expression to) {
        if (from is to || isEqual(from,to,null)) return v;
        auto fields=from.isTupleTy, targets=to.isTupleTy;
        if(fields && targets && fields.length==targets.length && fields.length) {
            string[] values;
            foreach(i;0..fields.length) {
                visit();
                values~=castValue(projection(fields,v,i),fields[i],targets[i]);
            }
            return product(targets,values);
        }
        auto i=isNumericTy(from), j=isNumericTy(to);
        if(!i || j<i || j>NumericType.ℝ) throw unsupported(to);
        if(i==NumericType.Bool) {
            v=v=="some true"?"some (1 : ℕ)":v=="some false"?"some (0 : ℕ)":"bit " ~ paren(v);
            i=NumericType.ℕt;
        }
        if(i==NumericType.ℕt && j==NumericType.ℝ) return "realOfNat " ~ paren(v);
        foreach(k;cast(int)i..cast(int)j)
            v=["","","toInt ","toRat ","toReal "][k] ~ paren(v);
        return v;
    }
    string lookup(Declaration d, Locals env) {
        for(; d; d=d.splitFrom) if(auto v=d in env) return *v;
        return null;
    }

    string point(string v) { return (checked?"ok ":"ret ") ~ paren(v); }

    string sequence(string source, string binder, string rest, Expression resultType) {
        auto op=checked?"sampleChecked":resultType is ℝ()?"sampleReal":"sample";
        return op ~ " " ~ paren(source) ~ " fun " ~ binder ~ " =>\n" ~ rest;
    }

    string constant(Expression e) {
        if(auto a=cast(TypeAnnotationExp)e) {
            if(!isNumericTy(a.e.type) || isNumericTy(a.type)<isNumericTy(a.e.type)) throw unsupported(a);
            return constant(a.e);
        }
        if(auto n=cast(LiteralExp)e) if(auto k=n.asIntegerConstant()) return text(k.get());
        if(auto u=cast(UMinusExp)e) return "(-" ~ constant(u.e) ~ ")";
        if(auto q=cast(DivExp)e) {
            auto d=cast(LiteralExp)q.e2;
            if(!d || !d.asIntegerConstant() || d.asIntegerConstant().get()<=0) throw unsupported(q);
            return paren(constant(q.e1) ~ " / " ~ constant(d));
        }
        throw unsupported(e);
    }
    string atomic(Expression e, Locals env) {
        if (auto id=cast(Identifier)e) {
            if(auto name=lookup(id.meaning,env)) return "some " ~ name;
            throw unsupported(e);
        }
        if (auto n=cast(LiteralExp)e) if(auto k=n.asIntegerConstant()) {
            if(e.type is Bool()) return k.get()==0?"some false":"some true";
            return "some (" ~ text(k.get()) ~ " : " ~ carrier(e.type) ~ ")";
        }
        if(auto t=cast(TupleExp)e) if(!t.e.length) return "some ()";
        return null;
    }
    // Do not introduce a draw for a pure partial operation. In particular a
    // test on an earlier continuous draw is a strict let, not a new measure.
    string negative(UMinusExp u, string v) {
        auto op=u.type is ℤt()?"negZ":u.type is ℚt()?"negQ":u.type is ℝ()?"negR":null;
        if(!op) throw unsupported(u);
        return op ~ " " ~ paren(castValue(v,u.e.type,u.type));
    }
    string value(Expression e,Locals env) {
        if(auto u=cast(UMinusExp)e) if(auto v=atomic(u.e,env)) return negative(u,v);
        if(auto b=cast(ABinaryExp)e) {
            if(cast(AndThenExp)e || cast(OrElseExp)e) return null;
            if(cast(DivExp)e && !isNonzero(b.e2,true)) return null;
            auto x=atomic(b.e1,env), y=atomic(b.e2,env);
            if(x && y) return binary(b,x,y);
        }
        if(auto u=cast(UNotExp)e) if(auto v=atomic(u.e,env)) return "Value.not " ~ paren(v);
        return null;
    }
    string read(Expression e, Locals env, Expression answer, Then next) {
        if(auto v=atomic(e,env)) return next(v);
        auto x=fresh();
        if(auto v=value(e,env))
            return "assign " ~ paren(v) ~ " fun " ~ x ~ " =>\n" ~ next("some " ~ x);
        auto term=program(e,env,e.type,true);
        return sequence(term,x,next("some " ~ x),answer);
    }

    string literal(Expression e, Expression[] items, Locals env) {
        auto fields=e.type.isTupleTy;
        if(!fields || fields.length!=items.length) throw unsupported(e);
        string[] values;
        string collect(size_t i) {
            if(i==items.length) return point(product(fields,values));
            visit();
            return read(items[i],env,e.type,(v){
                values~=castValue(v,items[i].type,fields[i]);
                return collect(i+1);
            });
        }
        return collect(0);
    }

    string binary(ABinaryExp b,string x,string y) {
        if(cast(AndExp)b) return "Value.and " ~ paren(x) ~ " " ~ paren(y);
        if(cast(OrExp)b) return "Value.or " ~ paren(x) ~ " " ~ paren(y);
        if(b.e1.type is Bool() && b.e2.type is Bool() && (cast(EqExp)b || cast(NeqExp)b)) {
            auto eq="Functions.eqB.apply " ~ paren(x) ~ " " ~ paren(y);
            return cast(EqExp)b?eq:"Value.not " ~ paren(eq);
        }
        auto cmp=cast(LtExp)b || cast(LeExp)b || cast(GtExp)b || cast(GeExp)b;
        if(cast(MulExp)b && b.type is Bool()) return "mulB " ~ paren(x) ~ " " ~ paren(y);
        bool equal=cast(EqExp)b || cast(NeqExp)b;
        auto t=b.type;
        if(cmp || equal) {
            t=isNumericTy(b.e1.type)>isNumericTy(b.e2.type)?b.e1.type:b.e2.type;
            if(t is Bool()) t=ℕt();
            if(equal && t is ℕt()) t=ℤt();
        }
        if(!isNumericTy(t) || isNumericTy(t)<NumericType.ℕt || isNumericTy(t)>NumericType.ℝ)
            throw unsupported(b);
        auto left=paren(castValue(x,b.e1.type,t)), right=paren(castValue(y,b.e2.type,t));
        auto suffix=["","","N","Z","Q","R"][isNumericTy(t)];
        if(equal) {
            if(cast(NeqExp)b)
                return "nonzero" ~ suffix ~ " (sub" ~ suffix ~ " " ~ left ~ " " ~ right ~ ")";
            return "eq" ~ suffix ~ " " ~ left ~ " " ~ right;
        }
        if(cmp) {
            auto op=cast(LtExp)b || cast(GtExp)b?"lt":"le";
            auto f=t is ℝ()?"Value." ~ op:"Functions." ~ op ~ suffix ~ ".apply";
            if(cast(GtExp)b || cast(GeExp)b) return f ~ " " ~ right ~ " " ~ left;
            return f ~ " " ~ left ~ " " ~ right;
        }
        if(cast(PowExp)b && isNumericTy(b.e2.type)<=NumericType.ℕt)
            return "Functions.pow" ~ suffix ~ "N.apply " ~ left ~ " " ~ paren(castValue(y,b.e2.type,ℕt()));
        if((cast(AddExp)b || cast(MulExp)b) && (t is ℕt() || t is ℝ()))
            return left ~ (cast(AddExp)b?" +":" *") ~ (t is ℕt()?"ₙ ":"ᵣ ") ~ right;
        if(cast(SubExp)b) {
            // The right operand is negated in its own signed type before
            // the addition widens both operands to a common carrier.
            auto signed=isNumericTy(b.e2.type)<=NumericType.ℤt ? ℤt() : b.e2.type;
            if(isNumericTy(signed)<isNumericTy(t)) {
                auto neg=signed is ℤt()?"negZ ":"negQ ";
                auto term=neg ~ paren(castValue(y,b.e2.type,signed));
                return "add" ~ suffix ~ " " ~ left ~ " " ~ paren(castValue(term,signed,t));
            }
        }
        auto op=cast(AddExp)b?"add":cast(MulExp)b?"mul":cast(SubExp)b?"sub":cast(DivExp)b?"div":null;
        if(!op) throw unsupported(b);
        return op ~ suffix ~ " " ~ left ~ " " ~ right;
    }

    string program(Expression e, Locals env, Expression resultType, bool strictLet=false) {
        visit();
        if(auto l=cast(LetExp)e) if(auto f=l.isForward(true)) {
            if(strictLet && isEqual(f.type,resultType,null)) {
                if(auto v=value(f,env)) return (checked?"evaluatedChecked ":"evaluated ") ~ paren(v);
                return read(f,env,resultType,(v)=>point(v));
            }
            return program(f,env,resultType);
        }
        if(auto a=cast(AssertExp)e) if(checked && isFalse(a.e)) return "check (some false) reject";
        if(auto v=atomic(e,env)) {
            if(e.type is Bool() && resultType is ℝ()) return point("bitReal " ~ paren(v));
            return point(castValue(v,e.type,resultType));
        }
        if(auto a=cast(TypeAnnotationExp)e) {
            if(!isNumericTy(a.e.type) || isNumericTy(a.type)<isNumericTy(a.e.type)) throw unsupported(a);
            if(a.type is resultType) return program(a.e,env,resultType);
        }
        if(!isEqual(e.type,resultType,null))
            return read(e,env,resultType,(v)=>point(castValue(v,e.type,resultType)));
        if(auto t=cast(TupleExp)e) return literal(t,t.e,env);
        if(auto v=cast(VectorExp)e) return literal(v,v.e,env);
        if(auto i=cast(IndexExp)e) {
            import std.conv : to;
            auto fields=i.e.type.isTupleTy;
            auto k=i.a.asIntegerConstant();
            if(!fields || !cast(LiteralExp)i.a || !k || k.get()<0 || k.get()>=fields.length)
                throw unsupported(i);
            auto j=k.get().to!size_t;
            return read(i.e,env,resultType,(v)=>point(castValue(projection(fields,v,j),fields[j],resultType)));
        }
        if(auto f=cast(FieldExp)e) if(f.f.name=="length" && !f.f.meaning)
            if(auto t=f.e.type.isTupleTy)
                return read(f.e,env,resultType,(v)=>point(text("some (",t.length," : ℕ)")));
        if(auto c=cast(CallExp)e) {
            auto name=isPreludeCall(c);
            if(name=="uniformInt") {
                auto args=cast(TupleExp)c.arg;
                if(!checked || !args || args.e.length!=2) throw unsupported(c);
                auto a=args.e[0], b=args.e[1];
                string endpoint(string v,Expression t) {
                    return paren(t is Bool()?"bitReal " ~ paren(v):castValue(v,t,ℝ()));
                }
                return read(a,env,resultType,(lo)=>read(b,env,resultType,(hi)=>
                    "uniformInt " ~ endpoint(lo,a.type) ~ " " ~ endpoint(hi,b.type)));
            }
            if (name=="flip" || name=="bernoulli" || name=="uniform" || name=="gauss" ||
                    name=="exponential" || name=="laplace") {
                auto coin=name=="flip" || name=="bernoulli";
                continuous |= !coin;
                auto args=cast(TupleExp)c.arg;
                auto term=coin?"flip":name;
                foreach(i,a;args?args.e:[c.arg]) {
                    auto id=cast(Identifier)a;
                    if(!i && (name=="gauss" || name=="laplace") && id && id.type is ℝ()) {
                        auto v=lookup(id.meaning,env);
                        if(!v) throw unsupported(a);
                        term~="At " ~ v;
                    } else term~=" " ~ constant(a);
                }
                return checked?"draw " ~ paren(term):term;
            }
            auto kind=isBuiltInCall(c);
            if (kind==BuiltIn.Expectation || kind==BuiltIn.Marginal) {
                if(checked || env.length) throw unsupported(e);
                auto v=paren(program(c.arg,env,c.arg.type));
                if(kind==BuiltIn.Marginal) return "marginal " ~ v;
                if(c.arg.type is ℝ()) return "expectationReal " ~ v;
                return "expectation " ~ v ~ " (fun x => " ~ castValue("x",c.arg.type,ℝ()) ~ ")";
            }
            if(auto id=cast(Identifier)c.e) if(id.meaning && !name) {
                if(auto fd=cast(FunctionDef)id.meaning.canonicalSource) {
                    if(fd.capturedDecls.length || fd.context || fd.isSquare || !fd.body_) throw unsupported(c);
                    string callee;
                    if(auto f=fd in functions) {
                        callee=*f;
                        if(callee=="self") {
                            if(fd !is current) throw unsupported(c);
                            callsSelf[fd]=true;
                        }
                    } else {
                        auto body=functionBody(fd,true);
                        callee=local(fd.getName,true);
                        functions[fd]=callee;
                        auto arrow=fd.params.length?carrier(fd.ftype.dom) ~ " → ":"";
                        helpers~="noncomputable def " ~ callee ~ " : " ~ arrow ~ (checked?"Checked ":"Program ") ~
                            carrier(fd.ret) ~ " :=\n  " ~ indent(body) ~ "\n\n";
                    }
                    if(!fd.params.length) {
                        if(c.arg.type !is unit || !cast(TupleExp)c.arg) throw unsupported(c);
                        return callee;
                    }
                    return argument(c.arg,fd.ftype.dom,env,resultType,(v)=>"assign " ~ paren(v) ~ " " ~ callee);
                }
            }
            throw unsupported(e);
        }
        if(auto b=cast(ABinaryExp)e) if(cast(AndThenExp)e || cast(OrElseExp)e)
            return read(b.e1,env,resultType,(x){
                auto right=program(b.e2,env,Bool());
                return cast(AndThenExp)e ? branch(x,right,point("some false"))
                                         : branch(x,point("some true"),right);
            });
        if(auto b=cast(ABinaryExp)e) return read(b.e1,env,resultType,(x)=>
            read(b.e2,env,resultType,(y){
                auto ret=point(binary(b,x,y));
                if(cast(DivExp)b && !isNonzero(b.e2,true)) {
                    if(!checked) throw unsupported(e);
                    auto d=isNumericTy(b.e2.type)<=NumericType.ℕt?ℤt():b.e2.type;
                    auto suffix=["","","N","Z","Q","R"][isNumericTy(d)];
                    return "check (nonzero" ~ suffix ~ " " ~ paren(castValue(y,b.e2.type,d)) ~ ") <|\n" ~ ret;
                }
                return ret;
            }));
        if(auto u=cast(UMinusExp)e) return read(u.e,env,resultType,(x)=>point(negative(u,x)));
        if(auto u=cast(UNotExp)e) return read(u.e,env,resultType,(x)=>point("Value.not " ~ paren(x)));
        if(auto i=cast(IteExp)e) {
            if(!i.then || !i.othw || i.then.s.length!=1 || i.othw.s.length!=1) throw unsupported(i);
            return read(i.cond,env,resultType,(p)=>branch(p,program(i.then.s[0],env,resultType),
                                                            program(i.othw.s[0],env,resultType)));
        }
        throw unsupported(e);
    }
    string branch(string p,string yes,string no) {
        return "branch " ~ paren(p) ~ "\n  " ~ indent(paren(yes)) ~ "\n  " ~ indent(paren(no));
    }

    string statements(Expression[] seq,Locals env, Expression resultType, Finish finish) {
        if (!seq.length) return finish(env);
        auto e=seq[0];
        visit();
        string next(Locals inner) { return statements(seq[1..$],inner,resultType,finish); }
        if(auto b=cast(CompoundExp)e) return statements(b.s,env,resultType,&next);
        if(auto f=cast(ForgetExp)e) if(!f.val) return next(env);
        if(auto r=cast(ReturnExp)e) return r.e?program(r.e,env,resultType):point("some ()");
        if(auto a=cast(AssertExp)e) {
            if(checked && isFalse(a.e)) return "check (some false) reject";
            if(!checked) {
                if(auto lit=cast(LiteralExp)a.e) if(auto k=lit.asIntegerConstant()) if(k.get()==1)
                    return "verifyTrue (some true) " ~ paren(next(env));
                throw unsupported(a);
            }
            return read(a.e,env,resultType,(p)=>"check " ~ paren(p) ~ " <|\n" ~ next(env));
        }
        if(auto o=cast(CObserveExp)e) {
            auto call=cast(CallExp)o.var;
            if(!call || isPreludeCall(call)!="gauss") throw unsupported(o);
            auto args=cast(TupleExp)call.arg;
            if(!args || args.e.length!=2) throw unsupported(o);
            string realValue(Expression a) {
                if(auto id=cast(Identifier)a) if(id.type is ℝ())
                    if(auto v=lookup(id.meaning,env)) return v;
                return paren("literalReal " ~ constant(a));
            }
            continuous=true;
            return "cobserveGauss " ~ realValue(args.e[0]) ~ " " ~ constant(args.e[1]) ~
                " " ~ realValue(o.val) ~ " <|\n" ~ next(env);
        }
        if(auto o=cast(ObserveExp)e) {
            if(isFalse(o.e)) return "observe (some false) reject";
            return read(o.e,env,resultType,(p)=>"observe " ~ paren(p) ~ " <|\n" ~ next(env));
        }
        if(auto i=cast(IteExp)e) {
            import ast.semantic_ : definitelyReturns;
            // A join passes the live binding to a single continuation.
            Declaration merged;
            bool join=i.then && i.othw && !definitelyReturns(i.then) && !definitelyReturns(i.othw);
            foreach(arm;[i.then,i.othw]) if(arm && arm.blscope_) foreach(d;arm.blscope_.mergedVars) {
                if(merged && merged !is d.mergedInto) join=false;
                merged=d.mergedInto;
            }
            join=join && merged !is null;
            auto state=join ? typeForDecl(merged) : resultType;
            string arm(CompoundExp b) {
                if(!b) return next(env);
                return statements(b.s,env,state,(Locals live){
                    auto after=live.dup;
                    if(b.blscope_) foreach(d;b.blscope_.mergedVars) {
                        auto v=lookup(d,live);
                        if(!v) continue;
                        if(join) return point(castValue("some " ~ v,typeForDecl(d),state));
                        after[d.mergedInto]=v;
                    }
                    if(join) throw unsupported(b);
                    return next(after);
                });
            }
            auto block=read(i.cond,env,state,(p)=>branch(p,arm(i.then),arm(i.othw)));
            if(!join) return block;
            auto after=env.dup;
            auto name=local(merged.getName);
            after[merged]=name;
            return sequence(block,name,next(after),resultType);
        }
        if(auto w=cast(WhileExp)e) return loop(w,env,resultType,&next);
        if(auto r=cast(RepeatExp)e) return counted(r,env,resultType,&next);
        auto def=cast(DefineExp)e;
        auto a=cast(AAssignExp)e;
        if(def || a) {
            Expression target=def ? def.e1 : a.e1;
            auto lhs=cast(Identifier)target;
            if(!lhs) throw unsupported(e);
            auto rhs=def?def.e2:a.e2;
            if(a && isOpAssignExp(a)) {
                import ast.parser : binaryOps;
                import ast.lexer;
                import std.algorithm : endsWith;
                static foreach(op;binaryOps) static if(op.endsWith("←") && op!="←")
                    if(auto upd=cast(BinaryExp!(Tok!op))a) rhs=upd.operation;
            }
            auto inner=env.dup;
            auto name=local(lhs.name);
            auto d=lhs.meaning;
            if(a) foreach(change;a.replacements)
                if(d is change.previous || d.isSplitFrom(change.previous)) d=change.new_;
            inner[d]=name;
            auto rest=next(inner);
            if(auto v=atomic(rhs,env)) return "assign " ~ paren(v) ~ " fun " ~ name ~ " =>\n" ~ rest;
            if(auto v=value(rhs,env)) return "assign " ~ paren(v) ~ " fun " ~ name ~ " =>\n" ~ rest;
            return sequence(program(rhs,env,rhs.type,true),name,rest,resultType);
        }
        throw unsupported(e);
    }

    // A state slot is initialized in its declared carrier. A widened
    // Boolean is the indicator of its value in that carrier.
    string loopValue(string name,Expression from,Expression to) {
        auto v="some " ~ name;
        if(from is Bool() && to !is Bool()) {
            if(to is ℝ()) return "bitReal " ~ paren(v);
            if(to is ℤt() || to is ℚt()) return "Value.mask " ~ paren(v) ~ " (some (1 : " ~ carrier(to) ~ "))";
        }
        return castValue(v,from,to);
    }

    // Only updated locals travel around the back edge. Values read from the
    // enclosing scope remain captures, so repeated reads share a single draw.
    string iteration(CompoundExp block,Locals env,Expression resultType,Finish next,
                     Expression condition,string count) {
        if(!block.blscope_) throw unsupported(block);
        recursive=true;
        auto before=env.dup, after=env.dup;
        Declaration[] exits;
        Expression[] types;
        string[] names, initial;
        foreach(d;block.blscope_.splitVars) if(auto seed=lookup(d.splitFrom,env))
            foreach(outgoing;block.blscope_.mergedVars)
                if(outgoing.getId==d.getId && !outgoing.isDerivedFrom(d)) {
                    auto ty=typeForDecl(d);
                    auto name=local(d.getName);
                    before[d.splitFrom]=before[d]=name;
                    after[outgoing.mergedInto]=name;
                    exits~=outgoing;
                    types~=ty;
                    names~=name;
                    initial~=loopValue(seed,typeForDecl(d.splitFrom),ty);
                    break;
                }
        // A loop with no live locals is a kernel over the unit state.
        auto state=types.length==1 ? types[0] : tupleTy(types);
        string pack(string[] values) {
            if(!values.length) return "some ()";
            return values.length==1 ? values[0] : product(state.isTupleTy,values);
        }
        auto name=names.length==1 ? names[0] : names.length ? fresh() : "_";
        auto param=paren(name ~ " : " ~ carrier(state));
        auto unpack=names.length>1?unpackFields(state,name,names):null;
        auto body=statements(block.s,before,resultType,(Locals live){
            string[] values;
            foreach(i,d;exits) {
                auto v=lookup(d,live);
                if(!v) throw unsupported(block);
                values~=loopValue(v,typeForDecl(d),types[i]);
            }
            if(values.length==1 && isEqual(typeForDecl(exits[0]),types[0],null))
                return "again " ~ lookup(exits[0],live);
            return "assign " ~ paren(pack(values)) ~ " again";
        });
        string head;
        if(condition) {
            auto cond=atomic(condition,before);
            if(!cond) cond=value(condition,before);
            auto op=cond?"whileTest":checked?"whileChecked":resultType is ℝ()?"whileLoopR":"whileLoop";
            if(!cond) cond=program(condition,before,Bool());
            head=op ~ " (fun " ~ param ~ " =>\n    " ~ indent(indent(unpack ~ cond)) ~ ")\n  (fun " ~ name;
        } else head="repeatLoop " ~ count ~ " (fun " ~ param;
        return "assign " ~ paren(pack(initial)) ~ " fun initial =>\n" ~
            head ~ " again =>\n    " ~ indent(indent(unpack ~ body)) ~ ")\n  initial (fun " ~ name ~
            " =>\n    " ~ indent(indent(unpack ~ next(after))) ~ ")";
    }

    string counted(RepeatExp r,Locals env,Expression resultType,Finish next) {
        if(!cast(LiteralExp)r.num) throw unsupported(r);
        auto count=r.num.asIntegerConstant();
        if(!count || count.get()<0 || count.get()>10) throw unsupported(r);
        countedLoop |= count.get()>1;
        return iteration(r.bdy,env,resultType,next,null,text(count.get()));
    }

    string loop(WhileExp w,Locals env,Expression resultType,Finish next) {
        return iteration(w.bdy,env,resultType,next,w.cond,null);
    }

    // Application evaluates arguments once, left to right. If the formal
    // product widens the fields, convert each at the point of packing.
    string argument(Expression e,Expression wanted,Locals env,Expression answer,Then next) {
        if(auto l=cast(LetExp)e) if(auto src=l.isForward(true))
            return argument(src,wanted,env,answer,next);
        if(auto t=cast(TupleExp)e) if(!isEqual(e.type,wanted,null)) {
            auto fields=wanted.isTupleTy;
            if(!fields || fields.length!=t.e.length) throw unsupported(e);
            string collect(size_t i,string[] xs) {
                if(i==fields.length) return next(product(fields,xs));
                return argument(t.e[i],fields[i],env,answer,(v)=>collect(i+1,xs~v));
            }
            return collect(0,null);
        }
        return read(e,env,answer,(v)=>next(e.type is Bool() && wanted is ℝ()
            ? "bitReal " ~ paren(v) : castValue(v,e.type,wanted)));
    }

    string functionBody(FunctionDef fd,bool helper=false) {
        if((fd.params.length && !helper) || !fd.body_ || fd.isSquare || fd.context) throw unsupported(fd);
        auto previous=current;
        current=fd;
        scope(exit) current=previous;
        functions[fd]="self";
        Locals initial;
        string[] names;
        foreach(p;fd.params) {
            auto v=local(p.getName);
            initial[p]=v;
            names~=v;
        }
        auto body=statements(fd.body_.s,initial,fd.ret,(Locals env){
            if(fd.ret is unit) return point("some ()");
            throw unsupported(fd);
        });
        bool rec=callsSelf.get(fd,false);
        recursive|=rec;
        if(!names.length) return rec?"recursive fun self =>\n  " ~ indent(body):body;
        auto name=fd.isTuple?fresh():names[0];
        if(fd.isTuple) body=unpackFields(fd.ftype.dom,name,names) ~ body;
        auto prefix=rec?"recursiveAt fun self ":"fun ";
        return prefix ~ paren(name ~ " : " ~ carrier(fd.ftype.dom)) ~ " =>\n  " ~ indent(body);
    }

    string unpackFields(Expression state,string name,string[] names) {
        auto first=suffixStart(state.isTupleTy);
        string unpack;
        foreach(i,v;names) {
            auto field=i<first ? name ~ ".1" : text(name," ⟨",i-first,", by decide⟩");
            unpack~="let " ~ v ~ " := " ~ field ~ "\n";
            if(i<first) name~=".2";
        }
        return unpack;
    }
}
