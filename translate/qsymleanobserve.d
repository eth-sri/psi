// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleanobserve;

// The argument of a continuous observation can denote a fresh draw, a
// score on an earlier binding, or a function of the coordinate being bound.
// Keep the graph and support in Lean. Solving the fibre belongs to qsym.
mixin template LeanObservations() {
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

    private string scoreDraw(Expression e,string target,Locals env,string rest) {
        continuous=true;
        if(auto density=continuousSource(e,env))
            return "cobserveSource " ~ paren(density) ~ " " ~ paren(target) ~ " <|\n" ~ rest;
        auto law=program(e,env,ℝ());
        return (checked?"cobserveChecked ":"cobserveDraw ") ~ paren(law) ~ " " ~ paren(target) ~ " <|\n" ~ rest;
    }

    private string observation(CObserveExp o,Locals env,Expression resultType,Finish next) {
        if(freshDraw(o.val))
            return read(o.var,env,resultType,(v)=>scoreDraw(o.val,widenValue(v,o.var.type,ℝ()),env,next(env)));
        if(!freshDraw(o.var)) throw unsupported(o);
        return scoreDraw(o.var,realCoordinate(o.val,env),env,next(env));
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
        auto o=cast(CObserveExp)first(seq[1]);
        if(!o || freshDraw(o.var) || freshDraw(o.val)) return null;
        auto binding=cast(DefineExp)first(seq[0]);
        auto lhs=binding?cast(Identifier)binding.e1:null;
        if(!lhs || lhs.type !is ℝ() || !freshDraw(binding.e2)) return null;
        bool refers(Expression e) {
            foreach(id;e.freeIdentifiers)
                if(id.meaning && id.meaning.canonicalSource is lhs.meaning.canonicalSource) return true;
            return false;
        }
        auto operand=o.var, target=o.val;
        if(!refers(operand)) {
            if(!refers(target)) return null;
            operand=o.val;
            target=o.var;
        }
        if(refers(target)) throw unsupported(o);
        continuous=true;
        auto x=local(lhs.name);
        auto inner=env.dup;
        inner[lhs.meaning]=x;
        auto y=realCoordinate(target,env);
        auto rest=statements(seq[2..$],inner,resultType,finish);
        if(cast(Identifier)forwarded(operand)) {
            auto scored=scoreDraw(binding.e2,"some " ~ x,env,rest);
            return "assign " ~ paren(y) ~ " fun " ~ x ~ " =>\n" ~ scored;
        }
        auto source=continuousSource(binding.e2,env);
        if(!source) throw unsupported(o);
        auto graph="fun " ~ x ~ " => " ~ realCoordinate(operand,inner);
        auto fibre="cobserveMap " ~ paren(source) ~ " " ~ paren(graph) ~ " " ~ paren(y);
        auto op=!checked && resultType is ℝ()?"sampleReal":"sample";
        return op ~ " " ~ paren(fibre) ~ " fun " ~ x ~ " =>\n" ~ rest;
    }
}
