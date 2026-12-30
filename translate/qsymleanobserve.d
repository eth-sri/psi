// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleanobserve;

// The argument of a continuous observation can denote a fresh draw, a
// score on an earlier binding, or a function of the coordinate being bound.
// Keep the graph and support in Lean. Solving the fibre belongs to qsym.
mixin template LeanObservations() {
    import qsymobserve : filteredSource, continuousSite, observingFunction, graphObservation, graphTargetExpression, observationOperand, unscopedStatement;
    import ast.expression, ast.declaration, ast.type;
    import ast.semantic_ : isPreludeCall;
    import std.conv : text;
    import std.algorithm : canFind;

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
    private string realCoordinate(Expression e,Locals env,Locals maps=null,string[Expression] axes=null) {
        visit();
        e=observationOperand(e);
        if(auto axis=e in axes) return "some " ~ *axis;
        if(auto id=cast(Identifier)e) {
            if(auto v=lookup(id.meaning,maps)) return v;
            return widenValue(atomic(e,env),e.type,ℝ());
        }
        if(auto a=cast(TypeAnnotationExp)e)
            if(isNumericTy(a.e.type) && isNumericTy(a.e.type)<=isNumericTy(a.type))
                return realCoordinate(a.e,env,maps,axes);
        if(auto u=cast(UMinusExp)e) if(axes.length || hasParameter(u.e))
            return "negR " ~ paren(realCoordinate(u.e,env,maps,axes));
        if(auto t=cast(IteExp)e) {
            if(!t.then || !t.othw || t.then.s.length!=1 || t.othw.s.length!=1) throw unsupported(e);
            auto test=coordinateTest(t.cond,env,maps);
            auto a=realCoordinate(t.then.s[0],env,maps), b=realCoordinate(t.othw.s[0],env,maps);
            return "addR (Value.mask " ~ paren(test) ~ " " ~ paren(a) ~
                ") (Value.mask (Value.not " ~ paren(test) ~ ") " ~ paren(b) ~ ")";
        }
        if(auto b=cast(ABinaryExp)e) {
            auto op=cast(AddExp)b?"addR":cast(SubExp)b?"subR":cast(MulExp)b?"mulR":null;
            if(cast(DivExp)b && (axes.length || hasParameter(b.e1)) && !hasParameter(b.e2)) op="divR";
            if(op) return op ~ " " ~ paren(realCoordinate(b.e1,env,maps,axes)) ~ " " ~ paren(realCoordinate(b.e2,env,maps,axes));
            if(cast(PowExp)b && cast(LiteralExp)b.e2) if(auto n=b.e2.asIntegerConstant()) if(n.get()>=0)
                return text("Option.map (fun (x : ℝ) => x ^ (",n.get()," : ℕ)) ",paren(realCoordinate(b.e1,env,maps,axes)));
        }
        return "some (literalReal " ~ constant(e) ~ ")";
    }

    private string coordinateTest(Expression e,Locals env,Locals maps) {
        visit();
        e=observationOperand(e);
        if(auto u=cast(UNotExp)e) return "Value.not " ~ paren(coordinateTest(u.e,env,maps));
        if(auto b=cast(ABinaryExp)e) {
            if(cast(AndExp)b || cast(AndThenExp)b || cast(OrExp)b || cast(OrElseExp)b)
                return (cast(AndExp)b || cast(AndThenExp)b?"Value.and ":"Value.or ") ~ paren(coordinateTest(b.e1,env,maps)) ~
                    " " ~ paren(coordinateTest(b.e2,env,maps));
            auto op=cast(EqExp)b || cast(NeqExp)b?"eqR":cast(LtExp)b || cast(GtExp)b?"Value.lt":
                cast(LeExp)b || cast(GeExp)b?"Value.le":null;
            if(op) {
                auto x=paren(realCoordinate(b.e1,env,maps)), y=paren(realCoordinate(b.e2,env,maps));
                auto test=op ~ " " ~ (cast(GtExp)b || cast(GeExp)b?y ~ " " ~ x:x ~ " " ~ y);
                return cast(NeqExp)b?"Value.not " ~ paren(test):test;
            }
        }
        if(e.type is Bool()) if(auto term=atomic(e,env)) return term;
        throw unsupported(e);
    }

    // This optional presentation only admits literal rational constants.
    // A closed PSI expression can still require a general checked argument.
    private string continuousSource(Expression e,Locals env) {
        try return literalSource(e,env);
        catch(Unsupported) { return null; }
    }

    private string literalSource(Expression e,Locals env) {
        auto c=cast(CallExp)forwarded(e);
        if(!c) return null;
        auto name=isPreludeCall(c);
        if(name=="exponential" && !hasParameter(c.arg) && literalScale(c.arg,true))
            return "exponentialSource " ~ constant(c.arg) ~ validLiteral;
        auto args=cast(TupleExp)c.arg;
        if(!args || args.e.length!=2) return null;
        auto a=args.e[0], b=args.e[1];
        if(name=="uniform" && !hasParameter(a) && !hasParameter(b))
            return "uniformSource " ~ constant(a) ~ " " ~ constant(b) ~ validLiteral;
        if((name=="gauss" || name=="laplace" && literalScale(b,true)) && !hasParameter(b)) {
            auto id=cast(Identifier)a;
            auto mean=id && a.type is ℝ()?lookup(id.meaning,env):paren("literalReal " ~ constant(a));
            if(mean) return name ~ "Source " ~ mean ~ " " ~ constant(b) ~ validLiteral;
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
        if(auto density=continuousSource(e,env)) {
            // Push the partial coordinate into the density. This preserves
            // a missing input without asking definitional equality to
            // decide the domains of a chain of numeric casts.
            strictScore=true;
            return "cobserveStrict " ~ paren(density);
        }
        auto law=program(e,env,ℝ());
        return (checked?"cobserveChecked ":"cobserveDraw ") ~ paren(law);
    }

    private string observation(CObserveExp o,Locals env,Expression resultType,Finish next) {
        string apply(Expression draw,string y) {
            auto g=filteredSource(draw);
            if(auto fd=g.callee) if(auto source=continuousSource(g.draws[$-1],env)) {
                continuous=true;
                string[Expression] axes;
                foreach(site;g.draws) {
                    auto name=local(g.name.name);
                    if(g.draws.length>1 || env.byValue.canFind(name))
                        name=local(g.name.name,text("axis",++serial));
                    axes[site]=name;
                }
                auto x=axes[g.draws[$-1]];
                Locals maps;
                if(fd.params.length) maps[fd.params[0]]=realCoordinate(g.argument,env);
                maps[g.name.meaning]=realCoordinate(g.value,env,maps,axes);
                foreach(filter;g.filters) {
                    auto test=coordinateTest(filter.e,env,maps);
                    source="observeSource " ~ paren(source) ~ " (fun " ~ x ~ " => " ~ test ~ ")";
                }
                auto graph="fun " ~ x ~ " => " ~ realCoordinate(g.result,env,maps);
                auto fibre="cobserveMap " ~ paren(source) ~ " " ~ paren(graph) ~ " " ~ paren(y);
                if(g.draws.length>1) {
                    foreach_reverse(site;g.draws[0..$-1]) {
                        auto saved=checked;
                        checked=false;
                        scope(exit) checked=saved;
                        auto d=program(site,env,ℝ());
                        fibre="sampleReal " ~ paren(d) ~ " fun " ~ axes[site] ~ " =>\n" ~ fibre;
                    }
                    return "Program.mk (Distribution.scaleValue (Distribution.massValue " ~
                        paren(fibre) ~ ".run) " ~ paren(next(env)) ~ ".run)";
                }
                auto op=!checked && resultType is ℝ()?"sampleReal":"sample";
                return op ~ " " ~ paren(fibre) ~ " fun _ =>\n" ~ next(env);
            }
            return likelihood(draw,env) ~ " " ~ paren(y) ~ " <|\n" ~ next(env);
        }
        if(freshDraw(o.val))
            return read(o.var,env,resultType,(v)=>apply(o.val,widenValue(v,o.var.type,ℝ())));
        if(!freshDraw(o.var)) throw unsupported(o);
        // Preserve partial computations in the source, including checks
        // nested inside an arithmetic expression. Resource or consistency
        // failures in the exporter must still propagate to its caller.
        string y;
        try y = realCoordinate(o.val,env);
        catch(Unsupported e) {
            if(!continuousSite(o.var)) throw e;
            return read(o.val,env,resultType,(v)=>apply(o.var,widenValue(v,o.val.type,ℝ())));
        }
        return apply(o.var,y);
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

    // Preserve the order of the writes and tests. Each real assignment is
    // a function of the original draw, used by the graph and again when
    // binding the values visible after the observation.
    private string observedGraph(Expression[] seq,Locals env,Expression resultType,Finish finish) {
        auto g=graphObservation(seq);
        if(!g.site) return null;
        auto source=continuousSource(g.binding.e2,env);
        if(!source) return null;
        continuous=true;
        auto lhs=cast(Identifier)g.binding.e1;
        auto x=bindingName(lhs.name,env);
        auto input=env.dup;
        auto draw=lhs.meaning;
        foreach(r;g.binding.replacements) if(r.previous is draw || draw.isSplitFrom(r.previous)) {
            draw=r.new_;
            break;
        }
        input[draw]=x;
        auto after=input.dup;
        Locals maps;
        string prefix, resume;
        foreach(step;g.steps) {
            if(step.guard) {
                auto test=coordinateTest(step.guard.e,input,maps);
                source="observeSource " ~ paren(source) ~ " (fun " ~ x ~ " => " ~ test ~ ")";
                continue;
            }
            auto value=realCoordinate(step.value,input,maps);
            auto fn=local(step.name.name,text("update",++serial));
            prefix~="let " ~ fn ~ " := fun (" ~ x ~ " : ℝ) => " ~ value ~ "\n";
            maps[step.dest]=fn ~ " " ~ x;
            auto dest=local(step.name.name,text("state",++serial));
            after[step.dest]=dest;
            resume~="assign " ~ paren(maps[step.dest]) ~ " fun " ~ dest ~ " =>\n";
        }
        auto value=realCoordinate(g.operand,input,maps);
        if(g.joint) value="subR " ~ paren(value) ~ " " ~ paren(realCoordinate(g.target,input,maps));
        auto graph="fun " ~ x ~ " => " ~ value;
        string y;
        if(g.named.name) {
            y=bindingName(g.named.name.name,after);
            after[g.named.dest]=y;
        }
        string rest;
        if(auto fd=g.observer) {
            if(fd in observing || (!g.resumeCaller && fd.ret !is resultType)) throw unsupported(g.site);
            auto p=local(fd.params[0].getName,text("argument",++serial));
            auto arg=realCoordinate(g.operand,after);
            auto inner=after.dup;
            inner[fd.params[0]]=p;
            {
                auto previous=current;
                observing[fd]=true;
                current=fd;
                scope(exit) { current=previous; observing.remove(fd); }
                rest=statements(fd.body_.s[1..$],inner,fd.ret,(Locals env){
                    if(fd.ret is unit) return point("some ()");
                    throw unsupported(fd);
                });
            }
            if(g.resumeCaller) {
                auto dest=g.store?cast(Identifier)g.store.e1:null;
                auto v=dest?bindingName(dest.name,inner):fresh();
                if(dest) after[dest.meaning]=v;
                rest=sequence(rest,v,statements(seq[g.end..$],after,resultType,finish),resultType);
            }
            rest=resume ~ "assign " ~ paren(arg) ~ " fun " ~ p ~ " =>\n" ~ rest;
        } else rest=resume ~ statements(seq[g.end..$],after,resultType,finish);
        string apply(string target) {
            auto fibre="cobserveMap " ~ paren(source) ~ " " ~ paren(graph) ~ " " ~ paren(target);
            auto op=!checked && resultType is ℝ()?"sampleReal":"sample";
            return op ~ " " ~ paren(fibre) ~ " fun " ~ x ~ " =>\n" ~ rest;
        }
        if(g.joint) return prefix ~ apply("some ((0 : ℤ) : ℝ)");
        if(!y && !graphTargetExpression(g.target)) return prefix ~ apply(realCoordinate(g.target,env));
        if(!y) y=fresh();
        auto other=program(g.target,env,g.target.type);
        auto use=apply(widenValue("some " ~ y,g.target.type,ℝ()));
        if(!checked) {
            // The graph target is always a bind, even for a pure
            // expression whose program is an explicit point mass.
            auto op=resultType is ℝ()?"sampleReal":"sample";
            return prefix ~ op ~ " " ~ paren(other) ~ " fun " ~ y ~ " =>\n" ~ use;
        }
        return prefix ~ "sampleTarget (sourceMass " ~ paren(source) ~ ") " ~ paren(other) ~
            " fun " ~ y ~ " =>\n" ~ use;
    }

    // Division may have a pole away from the source support. Extend the
    // map there by a value distinct from the query, so no extra
    // preimage can be introduced. A denominator from the incoming
    // environment instead requires the ordinary division check.
    private string observedRatio(DefineExp binding,Identifier lhs,DivExp ratio,Expression target,
            Locals env,Expression resultType,Finish finish,Expression[] tail,Identifier named=null) {
        auto source=continuousSource(binding.e2,env);
        if(!source) throw unsupported(binding);
        continuous=true;
        auto x=local(lhs.name);
        auto inner=env.dup;
        inner[lhs.meaning]=x;
        auto y=realCoordinate(target,env);
        auto n=realCoordinate(ratio.e1,inner), d=realCoordinate(ratio.e2,inner);
        auto direct="divR " ~ paren(n) ~ " " ~ paren(d);
        auto test="nonzeroR " ~ paren(d);
        bool varies;
        foreach(v;ratio.e2.freeIdentifiers)
            if(v.meaning && v.meaning.canonicalSource is lhs.meaning.canonicalSource) varies=true;
        auto map=direct;
        if(varies) map="addR (Value.mask " ~ paren(test) ~ " " ~ paren(direct) ~
            ") (Value.mask (Value.not " ~ paren(test) ~ ") (addR " ~ paren(y) ~ " (some ((1 : ℤ) : ℝ))))";
        string assign;
        if(named) {
            auto u=local(named.name);
            inner[named.meaning]=u;
            assign="assign " ~ paren(direct) ~ " fun " ~ u ~ " =>\n";
        }
        auto graph="fun " ~ x ~ " => " ~ map;
        auto fibre="cobserveMap " ~ paren(source) ~ " " ~ paren(graph) ~ " " ~ paren(y);
        auto op=!checked && resultType is ℝ()?"sampleReal":"sample";
        auto body=op ~ " " ~ paren(fibre) ~ " fun " ~ x ~ " =>\n" ~
            assign ~ statements(tail,inner,resultType,finish);
        return varies?body:"check " ~ paren(test) ~ " <|\n" ~ body;
    }

    import qsymjointobserve : JointSources, jointArguments, observedJoint;
    private JointSources jointSources;
    bool jointObservation;

    private string sampleJoint(Expression[] seq, Locals env, Expression resultType, Finish finish) {
        auto g=observedJoint(seq,jointSources);
        if(!g.producer || !checked) return null;
        auto f=g.producer;
        jointObservation=true;
        Locals locals;
        string prefix;
        if(g.parameter) {
            auto name=fresh();
            locals[g.parameter.meaning]=name;
            prefix="assign " ~ paren(atomic(g.parameter,env)) ~ " fun " ~ name ~ " =>\n";
        }
        string prior, restricted;
        {
            auto previous=current;
            current=f;
            scope(exit) current=previous;
            prior=statements(f.body_.s,locals.dup,f.ret,(Locals unused)=>"reject");
            restricted=statements(g.scored,locals,f.ret,(Locals unused)=>"reject");
        }
        auto source=prefix ~ "sampleOnChart " ~ paren(prior) ~ " " ~ paren(restricted);
        auto value=fresh();
        auto rest=pattern(g.binding.e1,f.ret,"some " ~ value,g.binding,env.dup,resultType,
            (Locals after)=>statements(g.unpack,after,resultType,
                (Locals unpacked)=>statements(seq[2..$],unpacked,resultType,finish)));
        return sequence(source,value,rest,resultType);
    }

    private string observedLocal(Expression[] seq,Locals env,Expression resultType,Finish finish) {
        if(seq.length<2) return null;
        alias first = unscopedStatement;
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
            if(named && named.type is ℝ() && site) if(auto e=cast(DivExp)observationOperand(mapping.e2))
                if(hasParameter(e.e2)) foreach(reverse;[false,true]) {
                    auto use=cast(Identifier)forwarded(reverse?site.val:site.var);
                    if(!use || !uses(use,named)) continue;
                    return observedRatio(binding,lhs,e,reverse?site.var:site.val,env,resultType,finish,seq[3..$],named);
                }
            if(named && named.type is mapping.e2.type && site && !refers(mapping.e2) &&
                    !continuousSite(forwarded(mapping.e2))) foreach(reverse;[false,true]) {
                auto u=cast(Identifier)forwarded(reverse?site.val:site.var);
                auto v=cast(Identifier)forwarded(reverse?site.var:site.val);
                if(u && v && refers(u) && uses(v,named)) return pair(mapping.e2,named);
            }
        }
        if(!o) return observedGraph(seq,env,resultType,finish);
        auto operand=o.var, target=o.val;
        if(!refers(operand)) {
            if(!refers(target)) return null;
            operand=o.val;
            target=o.var;
        }
        if(refers(target)) throw unsupported(o);
        if(auto e=cast(DivExp)observationOperand(operand)) if(hasParameter(e.e2))
            return observedRatio(binding,lhs,e,target,env,resultType,finish,seq[2..$]);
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
        auto graph="fun " ~ x ~ " => " ~ realCoordinate(operand,inner);
        string prefix;
        if(!source) {
            auto draw=program(binding.e2,env,ℝ());
            if(checked) return "cobserveCheckedMap " ~ paren(draw) ~ " " ~ paren(graph) ~ " " ~
                paren(y) ~ " fun " ~ x ~ " =>\n" ~ rest;
            auto d=fresh();
            prefix="assign " ~ paren(draw) ~ ".run fun " ~ d ~ " =>\n";
            source="densitySource ⟨some " ~ d ~ "⟩";
        }
        auto fibre="cobserveMap " ~ paren(source) ~ " " ~ paren(graph) ~ " " ~ paren(y);
        auto op=!checked && resultType is ℝ()?"sampleReal":"sample";
        return prefix ~ op ~ " " ~ paren(fibre) ~ " fun " ~ x ~ " =>\n" ~ rest;
    }
}
