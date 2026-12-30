// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymfamilies;

import ast.declaration, ast.expression, ast.type;
import qsym.familykernel : Binder, Signature, Term, normalizeFamily;
import qsymobserve : unscopedStatement;
import qsymshape : typeCallback, uniformTypeDomain;
import std.array : join, replace;
import std.conv : text;

// Read checked closures before monomorphic lowering. A static family is a
// function on Lean carriers. On escape it becomes a checked kernel indexed
// by qsym type codes, including the empty type. This keeps its value small
// enough to be sampled, without postulating a type of all small types.
private struct Expr {
    Term term;
    string src;
    bool family;
}

private struct Env {
    Expr[Declaration] locals;
    string[Declaration] types;
    // ProductTy binds its alpha-renamed identifiers lexically. The AST
    // intentionally clears declaration links within the signature.
    string[string] formals;
    Env nested() { return Env(locals.dup,types.dup,formals.dup); }
}

private final class Unsupported : Exception {
    this(string file=__FILE__, size_t line=__LINE__) { super("unsupported parametric kernel",file,line); }
}

private final class Reader {
    uint serial, count;
    bool[FunctionDef] active;
    Binder fresh(string name) {
        return Binder(text("_v",++serial),name);
    }

    void visit() {
        if(++count>1024) throw new Unsupported;
    }

    string carrier(Expression t, Env env) {
        visit();
        if(auto id=cast(Identifier)t) {
            if(!id.meaning) {
                if(auto name=id.name in env.formals) return *name;
            } else if(auto x=id.meaning.canonicalSource in env.types) return *x;
        }
        if(auto f=cast(FunTy)t) {
            if(typeCallback(f)) {
                auto inner=env.nested();
                string args;
                foreach(p;f.params) {
                    auto x=text("b",inner.formals.length);
                    args~=" (" ~ x ~ " : Binding.Ty)";
                    inner.formals[p.getName]=x ~ ".denote";
                    inner.types[p.canonicalSource]=x ~ ".denote";
                }
                return "(" ~ args ~ " → C " ~ carrier(f.cod,inner) ~ ")";
            }
            return "(CheckedClosure " ~ carrier(f.dom,env) ~ " " ~ carrier(f.cod,env) ~ ")";
        }
        if(t is unit) return "Unit";
        if(auto v=cast(VectorTy)t) if(v.isTupleTy)
            return text("(Fields ",v.length," ",carrier(v.next,env),")");
        if(auto fs=t.isTupleTy) {
            if(fs.length>1024) throw new Unsupported;
            string[] parts;
            foreach(i;0..fs.length) parts~=carrier(fs[i],env);
            if(!parts.length) throw new Unsupported;
            auto j=parts.length-1;
            while(j && parts[j-1]==parts[$-1]) --j;
            auto ty=text("(Fields ",parts.length-j," ",parts[$-1],")");
            foreach_reverse(i;0..j) ty="(" ~ parts[i] ~ " × " ~ ty ~ ")";
            return ty;
        }
        switch(isNumericTy(t)) {
        case NumericType.Bool: return "Bool";
        case NumericType.ℕt: return "ℕ";
        case NumericType.ℤt: return "ℤ";
        case NumericType.ℚt: return "ℚ";
        case NumericType.ℝ: return "ℝ";
        default: throw new Unsupported;
        }
    }

    Expr abstraction(FunctionDef fd, Env env) {
        if(!fd.body_ || fd in active || !fd.params.length) throw new Unsupported;
        active[fd]=true;
        scope(exit) active.remove(fd);
        auto inner=env.nested();
        Binder[] args;
        string binders;
        if(fd.isSquare) {
            if(!typeCallback(fd.ftype)) throw new Unsupported;
            foreach(p;fd.params) {
                auto v=fresh(p.getName);
                inner.types[p.canonicalSource]=v.key;
                binders~=" (" ~ v.key ~ " : Type)";
                args~=v;
            }
        } else {
            auto v=fresh(fd.isTuple?"args":fd.params[0].getName);
            auto ty=carrier(fd.ftype.dom,env);
            binders=" (" ~ v.key ~ " : " ~ ty ~ ")";
            if(fd.isTuple) {
                auto fields=fd.ftype.dom.isTupleTy;
                if(!fields || fields.length!=fd.params.length) throw new Unsupported;
                auto first=fields.length-1;
                auto last=carrier(fields[first],env);
                while(first && carrier(fields[first-1],env)==last) --first;
                string path;
                foreach(i,p;fd.params) {
                    auto part=path ~ (i<first?".1":text(" ⟨",i-first,", of_decide_eq_true rfl⟩"));
                    auto proj=Term.project(Term.symbol(v),part,text(i));
                    inner.locals[p.canonicalSource]=Expr(proj,"(" ~ v.key ~ part ~ ")");
                    if(i<first) path~=".2";
                }
            } else inner.locals[fd.params[0].canonicalSource]=Expr(Term.symbol(v),v.key);
            args~=v;
        }
        auto body=read(fd.body_.s,inner,fd.ret);
        auto t=body.term;
        foreach_reverse(v;args) t=Term.lambda(v,t);
        auto src="(fun" ~ binders ~ " => " ~ body.src ~ ")";
        if(!fd.isSquare) src="(fun" ~ binders ~ " => (" ~ body.src ~ ").run)";
        return Expr(t,src,fd.isSquare);
    }

    Expr atom(Expression e, Env env, bool staticUse=false) {
        visit();
        e=withoutIdentityAnnotations(e);
        // A pure function may be viewed at a weaker effect annotation.
        if(auto a=cast(TypeAnnotationExp)e) if(typeCallback(a.type) && typeCallback(a.e.type) &&
                a.annotationType==TypeAnnotationType.annotation && isSubtype(a.e.type,a.type) &&
                carrier(a.type,env)==carrier(a.e.type,env))
            return atom(a.e,env,staticUse);
        Expr a;
        if(auto id=cast(Identifier)e) {
            if(!id.meaning) throw new Unsupported;
            auto decl=id.meaning.canonicalSource;
            if(auto v=decl in env.locals) a=*v;
            else if(auto fd=cast(FunctionDef)decl) a=abstraction(fd,env);
            else throw new Unsupported;
        } else if(auto l=cast(LambdaExp)e) a=abstraction(l.fd,env);
        else if(auto n=cast(LiteralExp)e) {
            auto z=n.asIntegerConstant();
            if(!z) throw new Unsupported;
            auto ty=carrier(e.type,env);
            auto s=ty=="Bool" ? (z.get()?"true":"false") : text(z.get());
            auto value="(" ~ s ~ " : " ~ ty ~ ")";
            a=Expr(Term.symbol(Binder(value,s)),value);
        } else throw new Unsupported;
        if(a.family && !staticUse) {
            auto f=cast(FunTy)e.type;
            if(!f || f.params.length!=1) throw new Unsupported;
            auto x=fresh("_").key;
            a.src="(fun (" ~ x ~ " : Binding.Ty) => (" ~ a.src ~ " " ~ x ~ ".denote).run)";
            a.family=false;
        }
        return a;
    }

    // The checked reader emits the original application even when the
    // symbolic evaluator will be able to contract it.
    Expr compute(Expression e, Env env) {
        visit();
        auto c=cast(CallExp)withoutForwarding(e);
        if(!c) {
            auto v=atom(e,env);
            return Expr(Term.point(v.term),"ok (some " ~ v.src ~ ")");
        }
        if(c.isSquare) {
            auto f=atom(c.e,env,true);
            auto t=cast(Type)c.arg ? c.arg : staticTypeValue(c.arg);
            if(!t) throw new Unsupported;
            auto ty=carrier(t,env);
            auto schema=cast(FunTy)c.e.type;
            if(!typeCallback(schema) || schema.params.length!=1) throw new Unsupported;
            // Specialization can turn a mixed tuple into one finite vector.
            // Contract the call only when the two layouts still agree.
            auto inner=env.nested();
            auto p=schema.params[0];
            inner.formals[p.getName]="@carrier@";
            inner.types[p.canonicalSource]="@carrier@";
            if(carrier(schema.cod,inner).replace("@carrier@",ty)!=carrier(c.type,env))
                throw new Unsupported;
            auto arg=Term.symbol(Binder(ty,t.toString()));
            auto app=Term.apply(f.term,arg);
            if(f.family) return Expr(app,f.src ~ " " ~ ty);
            if(!isNumericTy(t) && t !is unit) throw new Unsupported;
            import qsymleansource : checkedParameterType;
            return Expr(app,"⟨" ~ f.src ~ " " ~ checkedParameterType(t) ~ "⟩");
        }
        auto a=atom(c.arg,env);
        auto sig=cast(FunTy)c.e.type;
        if(!sig) throw new Unsupported;
        if(carrier(sig.dom,env)!=carrier(c.arg.type,env)) {
            if(!cast(LiteralExp)c.arg || c.arg.type !is ℕt() || sig.dom !is ℝ()) throw new Unsupported;
            a.src="(" ~ a.src ~ " : ℝ)";
            a.term=Term.symbol(Binder(a.src,text((cast(LiteralExp)c.arg).asIntegerConstant().get())));
        }
        Expr call(Expr f) {
            return Expr(Term.apply(f.term,a.term),"applyClosure (some " ~ f.src ~ ") (some " ~ a.src ~ ")");
        }
        if(cast(CallExp)withoutForwarding(c.e)) {
            auto d=compute(c.e,env);
            auto v=fresh("_");
            auto rest=call(Expr(Term.symbol(v),v.key));
            return sequence(v,d,rest);
        }
        return call(atom(c.e,env));
    }

    Expr sequence(Binder x, Expr d, Expr k) {
        return Expr(Term.bind(x,d.term,k.term),
            "sampleChecked (" ~ d.src ~ ") fun " ~ x.key ~ " =>\n  " ~ k.src);
    }

    Expr read(Expression[] seq, Env env, Expression result) {
        visit();
        if(!seq.length) throw new Unsupported;
        auto e=unscopedStatement(seq[0]);
        if(auto r=cast(ReturnExp)e) {
            // A subtype check can also authorize an implicit numeric
            // conversion. Beta reduction alone cannot erase such a step.
            if(!r.e || carrier(result,env)!=carrier(r.e.type,env)) throw new Unsupported;
            return compute(r.e,env);
        }
        if(auto test=cast(AssertExp)e) {
            auto n=cast(LiteralExp)test.e;
            if(!n || !n.asIntegerConstant()) throw new Unsupported;
            if(!n.asIntegerConstant().get())
                return Expr(Term.fault(),"(check (some false) reject : Checked " ~ carrier(result,env) ~ ")");
            auto k=read(seq[1..$],env,result);
            return Expr(k.term,"check (some true) (" ~ k.src ~ ")");
        }
        Declaration decl;
        Expr d;
        bool strict;
        if(auto fd=cast(FunctionDef)e) {
            decl=fd;
            d=abstraction(fd,env);
        } else if(auto def=cast(DefineExp)e) {
            auto id=cast(Identifier)def.e1;
            if(!id || !id.meaning || def.witnesses.length) throw new Unsupported;
            if(carrier(id.type,env)!=carrier(def.e2.type,env)) throw new Unsupported;
            decl=id.meaning.canonicalSource;
            strict=cast(CallExp)withoutForwarding(def.e2) !is null;
            d=strict ? compute(def.e2,env) : atom(def.e2,env,true);
        } else throw new Unsupported;
        auto x=fresh("_");
        auto inner=env.nested();
        inner.locals[decl]=Expr(Term.symbol(x),x.key,d.family);
        auto k=read(seq[1..$],inner,result);
        if(strict) return sequence(x,d,k);
        return Expr(Term.local(x,d.term,k.term),"let " ~ x.key ~ " := " ~ d.src ~ "\n  " ~ k.src);
    }
}

string familyView(FunctionDef fd, bool raw, bool success, bool error, string path) {
    auto family=typeCallback(fd.ftype) && !uniformTypeDomain(fd.ftype);
    if(!family && (fd.isSquare || !typeCallback(fd.ret) || uniformTypeDomain(cast(FunTy)fd.ret)))
        return null;
    if(!fd.body_) return null;
    auto reader=new Reader;
    Env env;
    string binders, args;
    string[] names;
    string ty;
    Expr body;
    try {
        foreach(p;fd.params) {
            auto x=reader.fresh(p.getName);
            auto domain=family?"Type":reader.carrier(p.vtype,env);
            binders~=" (" ~ x.key ~ " : " ~ domain ~ ")";
            args~=" " ~ x.key;
            names~=p.getName;
            if(family) env.types[p.canonicalSource]=x.key;
            else env.locals[p.canonicalSource]=Expr(Term.symbol(x),x.key);
        }
        ty=reader.carrier(fd.ret,env);
        body=reader.read(fd.body_.s,env,fd.ret);
    } catch(Unsupported ex) {
        return null;
    }
    Signature[] signature;
    for(auto t=fd.ret;;) {
        auto f=cast(FunTy)t;
        auto poly=typeCallback(t);
        if(poly && f.params.length!=1) return null;
        signature~=Signature(t.toString(),poly?"Type":f?f.dom.toString():null,
            poly?f.params[0].getName:null);
        if(!f) break;
        t=f.cod;
    }
    auto normal=normalizeFamily(body.term,signature,names);
    if(!normal.valid || normal.failure) return null;
    if(path.length) {
        import qsymlean : checkAndWrite;
        auto code=import("model/PSI.lean") ~ "\n" ~ import("model/PSIParametric.lean") ~ text(
            "\ndef source",binders," : Checked ",ty," :=\n  ",body.src,"\n",
            "def result",binders," : ",ty," := ",normal.value,"\n",
            "theorem sourceSound",binders," : (source",args,").run = point (result",args,") :=\n  ",
            normal.proof,"\n#qsym_check_axioms sourceSound\n",
            "theorem reported",binders," : ",
            error ? "errorPr (source" ~ args ~ ").run = some 0 :=\n  showNoError" :
                "(successes (source" ~ args ~ ")).run = some (.dirac (result" ~ args ~ ")) :=\n  showPoint",
            " (sourceSound",args,")\n#qsym_check_axioms reported\nend\nend QSym.PSIProof\n");
        checkAndWrite(path,code);
    }
    if(error) return "0";
    if(success) return normal.view;
    auto axis=fd.retNames.join(",");
    auto prefix="p[" ~ axis ~ (names.length?"|" ~ names.join(","):"") ~ "] = ";
    return (raw?"":prefix) ~ normal.view ~ "[" ~ axis ~ "]";
}
