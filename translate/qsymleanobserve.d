// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleanobserve;

// The argument of a continuous observation can denote a fresh draw, a
// score on an earlier binding, or a function of the coordinate being bound.
// Keep the graph and support in Lean. Solving the fibre belongs to qsym.
mixin template LeanObservations() {
    import qsymobserve : continuousSite, observingFunction;
    import ast.expression, ast.declaration, ast.type;
    import ast.semantic_ : isPreludeCall;
    import std.conv : text;

    private bool hasParameter(Expression e) {
        foreach(id;e.freeIdentifiers) return true;
        return false;
    }

    private Expression forwarded(Expression e) {
        while(auto l=cast(LetExp)e) {
            auto value=l.isForward(true);
            if(!value) break;
            e=value;
        }
        return e;
    }

    // Only total pointwise arithmetic is allowed inside a coordinate map.
    private string realCoordinate(Expression e,Locals env) {
        visit();
        e=forwarded(e);
        if(auto id=cast(Identifier)e) return widenValue(atomic(e,env),e.type,ℝ());
        if(auto a=cast(TypeAnnotationExp)e)
            if(isNumericTy(a.e.type) && isNumericTy(a.e.type)<=isNumericTy(a.type))
                return realCoordinate(a.e,env);
        if(auto u=cast(UMinusExp)e) if(hasParameter(u.e))
            return "negR " ~ paren(realCoordinate(u.e,env));
        if(auto b=cast(ABinaryExp)e) {
            auto op=cast(AddExp)b?"addR":cast(SubExp)b?"subR":cast(MulExp)b?"mulR":null;
            if(op) return op ~ " " ~ paren(realCoordinate(b.e1,env)) ~ " " ~ paren(realCoordinate(b.e2,env));
            if(cast(PowExp)b && cast(LiteralExp)b.e2) if(auto n=b.e2.asIntegerConstant()) if(n.get()>=0)
                return text("Option.map (fun (x : ℝ) => x ^ (",n.get()," : ℕ)) ",paren(realCoordinate(b.e1,env)));
        }
        return "some (literalReal " ~ constant(e) ~ ")";
    }

    private string continuousSource(Expression e,Locals env) {
        auto c=cast(CallExp)forwarded(e);
        auto args=c?cast(TupleExp)c.arg:null;
        if(!args || args.e.length!=2) return null;
        auto name=isPreludeCall(c);
        auto a=args.e[0], b=args.e[1];
        if(name=="uniform" && !hasParameter(a) && !hasParameter(b))
            return "uniformSource " ~ constant(a) ~ " " ~ constant(b);
        if(name=="gauss" && !hasParameter(b)) {
            auto id=cast(Identifier)a;
            auto mean=id && a.type is ℝ()?lookup(id.meaning,env):paren("literalReal " ~ constant(a));
            if(mean) return "gaussSource " ~ mean ~ " " ~ constant(b);
        }
        return null;
    }

    private bool freshDraw(Expression e) {
        if(auto c=cast(CallExp)e) if(!c.isDeterministic()) return true;
        if(cast(LambdaExp)e || cast(FunctionDef)e) return false;
        foreach(child;e.components) if(child && freshDraw(child)) return true;
        return false;
    }

    private string likelihood(Expression e,Locals env) {
        continuous=true;
        if(auto density=continuousSource(e,env))
            return "cobserveSource " ~ paren(density);
        auto law=program(e,env,ℝ());
        return (checked?"cobserveChecked ":"cobserveDraw ") ~ paren(law);
    }

    private string observation(CObserveExp o,Locals env,Expression resultType,Finish next) {
        string apply(Expression draw,string y) {
            return likelihood(draw,env) ~ " " ~ paren(y) ~ " <|\n" ~ next(env);
        }
        if(freshDraw(o.val))
            return read(o.var,env,resultType,(v)=>apply(o.val,widenValue(v,o.var.type,ℝ())));
        if(!freshDraw(o.var)) throw unsupported(o);
        return apply(o.var,realCoordinate(o.val,env));
    }

    private bool[FunctionDef] observing;
    private string observedCall(CallExp c,Locals env,Expression resultType,DefineExp binding=null,
            DefineExp store=null,Expression[] tail=null,Finish finish=null) {
        Expression target;
        auto fd=observingFunction(c,target);
        if(!fd || fd in observing) return null;
        auto source=c.arg;
        Identifier lhs;
        if(binding) {
            lhs=cast(Identifier)binding.e1;
            auto arg=cast(Identifier)forwarded(source);
            if(!lhs || !arg || arg.meaning.canonicalSource !is lhs.meaning.canonicalSource) return null;
            source=binding.e2;
        }
        if(!freshDraw(source)) return null;
        observing[fd]=true;
        scope(exit) observing.remove(fd);
        auto parameter=local(fd.params[0].getName);
        auto inner=env.dup;
        inner[fd.params[0]]=parameter;
        string body() {
            auto previous=current;
            current=fd;
            scope(exit) current=previous;
            return statements(fd.body_.s[1..$],inner,fd.ret,(Locals after){
                if(fd.ret is unit) return point("some ()");
                throw unsupported(fd);
            });
        }
        auto y=realCoordinate(target,env);
        auto name=local(fd.getName);
        auto result="let " ~ name ~ " := fun (" ~ parameter ~ " : ℝ) =>\n  " ~ indent(body()) ~
            "\ncobserveAt " ~ paren(likelihood(source,env)) ~ " " ~ paren(y) ~ " " ~ name;
        // Nested calls must start a layout block inside the surrounding sample.
        result=paren("\n  " ~ indent(result));
        if(!store) return result;
        auto dest=cast(Identifier)store.e1;
        if(!dest) throw unsupported(store);
        auto after=env.dup;
        auto z=local(dest.name), x=local(lhs.name);
        after[lhs.meaning]=x;
        after[dest.meaning]=z;
        auto rest="assign " ~ paren(y) ~ " fun " ~ x ~ " =>\n" ~ statements(tail,after,resultType,finish);
        return sequence(result,z,rest,resultType);
    }

    private string observedLocal(Expression[] seq,Locals env,Expression resultType,Finish finish) {
        if(seq.length<2) return null;
        Expression first(Expression statement) {
            while(auto b=cast(CompoundExp)statement) {
                if(!b.s.length || b.blscope_) return null;
                foreach(t;b.s[1..$]) {
                    auto drop=cast(ForgetExp)t;
                    if(!drop || drop.val) return null;
                }
                statement=b.s[0];
            }
            return statement;
        }
        auto binding=cast(DefineExp)first(seq[0]);
        auto lhs=binding?cast(Identifier)binding.e1:null;
        if(!lhs || lhs.type !is ℝ() || !freshDraw(binding.e2)) return null;
        if(auto ret=cast(ReturnExp)first(seq[1])) if(ret.e && ret.e.type is resultType)
            if(auto result=observedCall(cast(CallExp)forwarded(ret.e),env,resultType,binding))
                return result;
        if(auto store=cast(DefineExp)first(seq[1]))
            if(auto result=observedCall(cast(CallExp)forwarded(store.e2),env,resultType,
                    binding,store,seq[2..$],finish)) return result;
        bool uses(Expression e,Identifier id) {
            foreach(v;e.freeIdentifiers)
                if(v.meaning && v.meaning.canonicalSource is id.meaning.canonicalSource) return true;
            return false;
        }
        bool refers(Expression e) {return uses(e,lhs);}
        string pair(Expression target,Identifier named=null) {
            continuous=true;
            auto y=named?local(named.name):fresh();
            auto x=local(lhs.name);
            auto inner=env.dup;
            inner[lhs.meaning]=x;
            if(named) inner[named.meaning]=y;
            auto v=widenValue("some " ~ y,target.type,ℝ());
            auto rest="assign " ~ paren(v) ~ " fun " ~ x ~ " =>\n" ~
                statements(seq[(named?3:2)..$],inner,resultType,finish);
            auto draw=program(binding.e2,env,ℝ());
            auto other=program(target,env,target.type);
            auto use="fun " ~ y ~ " =>\n" ~ rest;
            if(!checked) return sequence(other,y,"cobserveDraw " ~ paren(draw) ~ " " ~
                paren(v) ~ " <|\n" ~ rest,resultType);
            return "cobservePair " ~ paren(draw) ~ " " ~ paren(other) ~ " (fun " ~ y ~ " => " ~ v ~ ") " ~ use;
        }
        auto o=cast(CObserveExp)first(seq[1]);
        if(!o && seq.length>=3) {
            auto mapping=cast(DefineExp)first(seq[1]);
            auto named=mapping?cast(Identifier)mapping.e1:null;
            auto site=cast(CObserveExp)first(seq[2]);
            if(named && named.type is mapping.e2.type && site && !refers(mapping.e2) &&
                    !continuousSite(forwarded(mapping.e2))) foreach(reverse;[false,true]) {
                auto u=cast(Identifier)forwarded(reverse?site.val:site.var);
                auto v=cast(Identifier)forwarded(reverse?site.var:site.val);
                if(u && v && refers(u) && uses(v,named)) return pair(mapping.e2,named);
            }
        }
        if(!o) return null;
        auto operand=o.var, target=o.val;
        if(!refers(operand)) {
            if(!refers(target)) return null;
            operand=o.val;
            target=o.var;
        }
        if(refers(target)) throw unsupported(o);
        if(cast(Identifier)forwarded(operand) && !continuousSite(forwarded(target)) &&
                (cast(IndexExp)forwarded(target) || freshDraw(target)))
            return pair(target);
        if(freshDraw(o.var) || freshDraw(o.val)) return null;
        continuous=true;
        auto x=local(lhs.name);
        auto inner=env.dup;
        inner[lhs.meaning]=x;
        auto y=realCoordinate(target,env);
        auto rest=statements(seq[2..$],inner,resultType,finish);
        if(cast(Identifier)forwarded(operand))
            return "cobserveAt " ~ paren(likelihood(binding.e2,env)) ~ " " ~ paren(y) ~
                " fun " ~ x ~ " =>\n" ~ rest;
        auto source=continuousSource(binding.e2,env);
        if(!source) throw unsupported(o);
        auto graph="fun " ~ x ~ " => " ~ realCoordinate(operand,inner);
        auto fibre="cobserveMap " ~ paren(source) ~ " " ~ paren(graph) ~ " " ~ paren(y);
        auto op=!checked && resultType is ℝ()?"sampleReal":"sample";
        return op ~ " " ~ paren(fibre) ~ " fun " ~ x ~ " =>\n" ~ rest;
    }
}
