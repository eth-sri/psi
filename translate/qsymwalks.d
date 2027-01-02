// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymwalks;

import ast.declaration, ast.expression, ast.type;
import ast.semantic_ : isPreludeCall, isPreludeSymbol;
import qsym.walk;
import qsym.walkmask : Guard;
import qsym.number : Rational;
import qsymfresh : number;
import qsymobserve : unscopedStatement;
import std.algorithm : canFind;
import std.array : join;
import std.conv : text;

// The environment stores immutable values, including the *old* versions
// of variables captured by earlier assignments. Tuple construction and
// selection do not create new random variables.
private struct Register {
    Form value;
    Register[] fields;
    Rational* constant;
    size_t cost=1;

    void append(Register v) {
        cost+=v.cost;
        if(cost>Form.budget) throw new OutsideWalk;
        fields~=v;
    }

    void flatten(ref Form[] outValues) {
        if(constant) throw new OutsideWalk;
        if(value) outValues~=value;
        else foreach(ref child;fields) child.flatten(outValues);
    }

    Register rebuild(ref Form[] values) {
        if(value) {
            if(!values.length) throw new OutsideWalk;
            auto head=values[0];
            values=values[1..$];
            return Register(head);
        }
        Register row;
        foreach(ref child;fields) row.append(child.rebuild(values));
        return row;
    }

    Form scalar() {
        if(!value) throw new OutsideWalk;
        return value;
    }
}

private Expression[] components(Expression e) {
    if(auto a=cast(VectorExp)e) return a.e;
    if(auto a=cast(TupleExp)e) return a.e;
    return null;
}

private struct Reader {
    Plan plan;
    Register[Declaration] env;
    Declaration[Declaration] versions;
    string[] names;
    string params, args;
    Clock bodyClock;
    Guard[] scopeTests;
    bool hasLoop, hasGeometric, hasCoin, scalarLoop;

    Declaration resolve(Identifier id) {
        if(!id || !id.meaning) throw new OutsideWalk;
        foreach(d;id.meaning.derivedSequence) {
            if(auto key=d.canonicalSource in versions) return *key;
            if(d.canonicalSource in env) return d.canonicalSource;
        }
        throw new OutsideWalk;
    }

    bool probability(Expression e,out Rational p) {
        e=withoutForwarding(e);
        if(auto id=cast(Identifier)e) {
            if(auto init=id.getInitializer()) return number(init,p);
            auto x=env[resolve(id)];
            if(!x.constant) return false;
            p=*x.constant;
            return true;
        }
        return number(e,p);
    }

    Register evaluate(Expression e) {
        e=withoutForwarding(e);
        if(auto id=cast(Identifier)e) {
            if(auto init=id.getInitializer()) {
                Rational value;
                if(!number(init,value)) throw new OutsideWalk;
                e=init;
            } else return env[resolve(id)];
        }
        if(auto lit=cast(LiteralExp)e) {
            auto n=lit.asIntegerConstant;
            if(n && n.get()>=0) return Register(Form.lit(text(n.get())));
        }
        Rational q;
        if(number(e,q)) {
            auto r=new Rational;
            *r=q;
            return Register(null,null,r);
        }
        if(auto xs=components(e)) {
            Register row;
            foreach(x;xs) row.append(evaluate(x));
            return row;
        }
        if(auto index=cast(IndexExp)e) {
            auto row=evaluate(index.e);
            return row.fields[position(index,row)];
        }
        if(auto a=cast(IteExp)e) return conditional(a,true);
        if(auto a=cast(AndExp)e) return logical(a,true,false);
        if(auto a=cast(OrExp)e) return logical(a,false,false);
        if(auto a=cast(AndThenExp)e) return logical(a,true,true);
        if(auto a=cast(OrElseExp)e) return logical(a,false,true);
        if(auto a=cast(UNotExp)e) {
            auto test=evaluate(a.e).scalar;
            if(!test.expand.finiteTest) throw new OutsideWalk;
            return Register(Form.select(test,Form.lit("0"),Form.lit("1")));
        }
        if(auto b=cast(ABinaryExp)e) {
            auto bits=b.e1.type is Bool() && b.e2.type is Bool();
            if(bits && cast(BitAndExp)b) return logical(b,true,false);
            if(bits && cast(BitOrExp)b) return logical(b,false,false);
            auto op=cast(EqExp)b?K.equal:
                cast(NeqExp)b || cast(XorExp)b || bits && cast(BitXorExp)b?K.ne:
                cast(LtExp)b || cast(GtExp)b?K.lt:cast(LeExp)b || cast(GeExp)b?K.le:K.literal;
            if(op!=K.literal) {
                auto x=evaluate(b.e1).scalar;
                auto y=evaluate(b.e2).scalar;
                if(!x.expand.finiteTest || !y.expand.finiteTest) throw new OutsideWalk;
                return Register(cast(GtExp)b || cast(GeExp)b?
                    Form.binary(op,y,x):Form.binary(op,x,y));
            }
        }
        if(auto a=cast(AddExp)e) {
            auto x=evaluate(a.e1).scalar;
            return Register(x.plus(evaluate(a.e2).scalar));
        }
        if(auto a=cast(MulExp)e) {
            auto x=evaluate(a.e1).scalar;
            return Register(x.times(evaluate(a.e2).scalar));
        }
        if(auto power=cast(PowExp)e) {
            auto x=evaluate(power.e1).scalar;
            auto k=evaluate(power.e2).scalar;
            if(k.kind!=K.literal || k.number.zero) throw new OutsideWalk;
            auto result=x;
            for(size_t i=1;i<k.number.numerator;++i) result=result.times(x);
            return Register(result);
        }
        if(auto call=cast(CallExp)e) {
            auto callee=call.e;
            if(auto inst=cast(CallExp)callee) if(inst.isSquare) callee=inst.e;
            auto name=isPreludeSymbol(cast(Identifier)callee);
            if(name=="vector" || name=="array") {
                // Evaluate the seed once. Shared subrows have the same
                // expansion cost as the corresponding tuple literal.
                auto args=cast(TupleExp)call.arg;
                if(!args || args.e.length!=2) throw new OutsideWalk;
                auto n=evaluate(args.e[0]).scalar;
                if(n.kind!=K.literal || n.number.zero) throw new OutsideWalk;
                auto seed=evaluate(args.e[1]);
                if(n.number.numerator>(Form.budget-1)/seed.cost) throw new OutsideWalk;
                Register row;
                row.fields=new Register[cast(size_t)n.number.numerator.toLong()];
                row.fields[]=seed;
                row.cost+=row.fields.length*seed.cost;
                return row;
            }
            Rational p;
            auto primitive=isPreludeCall(call);
            if(primitive=="binomial" && !bodyClock) {
                auto args=cast(TupleExp)call.arg;
                if(!args || args.e.length!=2 || !probability(args.e[1],p)) throw new OutsideWalk;
                auto count=evaluate(args.e[0]).scalar;
                auto c=new Clock(plan.clocks.length,p,null,Clock.Source.binomial,count);
                enable(c);
                c.solve(null);
                plan.clocks~=c;
                return Register(c.returned[0]);
            }
            bool coin=primitive=="flip" || primitive=="bernoulli";
            if((coin || primitive=="geometric") && probability(call.arg,p)) {
                if(bodyClock) {
                    if(!coin) throw new OutsideWalk;
                    return Register(bodyClock.fresh(p,scopeTests));
                }
                if(coin) hasCoin=true;
                else hasGeometric=true;
                auto c=new Clock(plan.clocks.length,coin?p:Rational(1)-p,null,
                    coin?Clock.Source.coin:Clock.Source.geometric);
                enable(c);
                c.solve(null);
                plan.clocks~=c;
                return Register(c.returned[0]);
            }
        }
        throw new OutsideWalk;
    }

    size_t position(IndexExp index,Register row) {
        auto k=evaluate(index.a).scalar;
        if(k.kind!=K.literal || k.number.numerator>=row.fields.length) throw new OutsideWalk;
        return cast(size_t)k.number.numerator.toLong();
    }

    void assign(Expression target,Register v,bool define) {
        if(!define) if(auto index=cast(IndexExp)target) {
            auto row=evaluate(index.e);
            row.fields=row.fields.dup;
            auto i=position(index,row);
            row.cost=row.cost-row.fields[i].cost+v.cost;
            if(row.cost>Form.budget) throw new OutsideWalk;
            row.fields[i]=v;
            return assign(index.e,row,false);
        }
        if(auto id=cast(Identifier)target) {
            if(!id.meaning) throw new OutsideWalk;
            auto key=define?id.meaning.canonicalSource:resolve(id);
            env[key]=v;
            return;
        }
        auto xs=components(target);
        if(!xs.length || xs.length!=v.fields.length) throw new OutsideWalk;
        foreach(i,x;xs) assign(x,v.fields[i],define);
    }

    // A strong assignment may allocate a new declaration with no ancestral
    // link. Follow the semantic replacement record, never the printed name.
    void link(AAssignExp.Replacement[] changes) {
        foreach(change;changes) {
            foreach(d;change.previous.derivedSequence) {
                auto key=d.canonicalSource;
                if(auto previous=key in versions) key=*previous;
                if(key in env) {
                    versions[change.new_.canonicalSource]=key;
                    break;
                }
            }
        }
    }

    // The two arms share incoming captures. A fork extends the same
    // source schedule, recording the tests that enable its own draws.
    Reader fork(Form test,bool yes) {
        auto b=this;
        b.scopeTests=scopeTests ~ Guard(test,yes);
        b.env=env.dup;
        b.versions=versions.dup;
        return b;
    }

    void scheduleFrom(ref Reader b) {
        plan=b.plan;
        hasLoop=b.hasLoop;
        hasCoin=b.hasCoin;
        hasGeometric=b.hasGeometric;
    }

    void resume(ref Reader b) {
        scheduleFrom(b);
        foreach(k,v;b.versions) if(v in env) versions[k]=v;
    }

    static Form enabled(Guard[] tests) {
        auto gate=Form.lit("1"), zero=Form.lit("0");
        foreach_reverse(g;tests)
            gate=g.yes?Form.select(g.test,gate,zero):Form.select(g.test,zero,gate);
        return gate;
    }

    void enable(Clock c) {
        if(scopeTests.length) c.guard=enabled(scopeTests);
    }

    Register merge(Form test,Register a,Register b) {
        if(a.value && b.value)
            return a.value is b.value?a:Register(Form.select(test,a.value,b.value));
        if(a.value || b.value || a.constant!=b.constant || a.fields.length!=b.fields.length)
            throw new OutsideWalk;
        if(a.constant) return a;
        Register r;
        foreach(i,v;a.fields) r.append(merge(test,v,b.fields[i]));
        return r;
    }

    Form condition(IteExp e,out bool invert) {
        auto test=evaluate(e.cond).scalar;
        invert=test.kind==K.select && test.l.kind==K.literal && test.l.number.zero &&
            test.r.kind==K.literal && test.r.number.one;
        if(invert) test=test.control;
        if(!test.expand.finiteTest) throw new OutsideWalk;
        return test;
    }

    // Use one join for statement branches and expression branches.
    // Evaluate the condition only once, before entering either arm.
    Register conditional(IteExp e,bool expression=false) {
        bool invert;
        auto test=condition(e,invert);
        Reader branch(CompoundExp arm,bool positive,out Register result) {
            auto b=fork(test,positive);
            auto seq=arm?arm.s:null;
            if(expression && !seq.length) throw new OutsideWalk;
            foreach(s;seq[0..$-(expression?1:0)]) b.statement(s);
            if(expression) result=b.evaluate(unscopedStatement(seq[$-1]));
            resume(b);
            return b;
        }
        Register x,y;
        auto yes=branch(invert?e.othw:e.then,true,x);
        auto no=branch(invert?e.then:e.othw,false,y);
        foreach(key,ref value;env) value=merge(test,yes.env[key],no.env[key]);
        return expression?merge(test,x,y):Register.init;
    }

    Register logical(ABinaryExp e,bool conjunction,bool lazyRight) {
        auto p=evaluate(e.e1).scalar;
        if(!p.expand.finiteTest) throw new OutsideWalk;
        auto b=lazyRight?fork(p,conjunction):this;
        auto q=b.evaluate(e.e2).scalar;
        if(!q.expand.finiteTest) throw new OutsideWalk;
        resume(b);
        if(lazyRight) foreach(key,ref value;env)
            value=conjunction?merge(p,b.env[key],value):merge(p,value,b.env[key]);
        auto one=Form.lit("1"), zero=Form.lit("0");
        if(e.e2.type !is Bool()) q=Form.select(q,one,zero);
        return Register(conjunction?Form.select(p,q,zero):Form.select(p,one,q));
    }

    void statement(Expression s) {
        auto e=unscopedStatement(s);
        if(auto d=cast(DefineExp)e) {
            assign(d.e1,evaluate(d.e2),true);
            link(d.replacements);
            return;
        }
        if(auto a=cast(AAssignExp)e) link(a.replacements);
        if(auto a=cast(AssignExp)e) return assign(a.e1,evaluate(a.e2),false);
        if(auto a=cast(AddAssignExp)e)
            return assign(a.e1,Register(evaluate(a.e1).scalar.plus(evaluate(a.e2).scalar)),false);
        if(auto a=cast(MulAssignExp)e)
            return assign(a.e1,Register(evaluate(a.e1).scalar.times(evaluate(a.e2).scalar)),false);
        if(auto branch=cast(IteExp)e) { conditional(branch); return; }
        if(!bodyClock) {
            if(auto w=cast(WhileExp)e) {
                auto guard=cast(CallExp)withoutForwarding(w.cond);
                Rational q;
                if(!guard || !["flip","bernoulli"].canFind(isPreludeCall(guard)) ||
                        !probability(guard.arg,q)) throw new OutsideWalk;
                return loop(w.bdy,q);
            }
            if(auto r=cast(RepeatExp)e) return loop(r.bdy,Rational.init,evaluate(r.num).scalar);
            if(auto f=cast(ForExp)e) return ranged(f);
        }
        throw new OutsideWalk;
    }

    // Lower a natural range to a counted loop with an ordinary evolving
    // counter. Capture both bounds before any assignment in the body.
    void ranged(ForExp f) {
        auto range=f.aggr.isRange;
        if(!range || !f.loopVar) throw new OutsideWalk;
        auto start=evaluate(range.left).scalar;
        Form stride=Form.lit("1");
        bool down;
        if(range.step) {
            auto step=withoutForwarding(range.step);
            if(auto neg=cast(UMinusExp)step) {
                down=true;
                step=neg.e;
            }
            stride=evaluate(step).scalar;
            import qsym.walkrange : positive;
            if(!positive(stride)) throw new OutsideWalk;
        }
        bool unit=!down && stride.kind==K.literal && stride.number.one;
        auto end=evaluate(range.right).scalar;
        auto left=range.leftExclusive, right=range.rightExclusive;
        // A unit range from zero is already a visit count.
        if(unit && !left && right && start.kind==K.literal && start.number.zero)
            return loop(f.bdy,Rational.init,end,f.loopVar,start);
        auto count=Form.range(K.span,start,end,stride,left,right,down);
        if(down) {
            // Delay choosing a traversal until we know whether the
            // transition reads the index and whether visits commute.
            loop(f.bdy,Rational.init,count,f.loopVar);
        } else {
            auto first=Form.range(K.first,start,end,stride,left,right,down);
            loop(f.bdy,Rational.init,count,f.loopVar,first,stride);
        }
        hasLoop=true;
    }

    // Only writes cross the back edge. The body is interpreted once with
    // formal slots, using precisely the same straight-line rules as outside.
    void loop(CompoundExp block,Rational q,Form limit=null,Declaration counter=null,Form first=null,Form delta=null) {
        Declaration[] keys;
        Form[] inputs;
        // Temporaries created during a visit are not state variables,
        // even if later assignments replace their declarations.
        bool[Declaration] locals;
        bool temporary(Declaration d) {
            foreach(v;d.derivedSequence) if(v.canonicalSource in locals) return true;
            return false;
        }
        void remember(Expression e) {
            if(auto id=cast(Identifier)e) {
                if(id.meaning) locals[id.meaning.canonicalSource]=true;
            } else foreach(x;components(e)) remember(x);
        }
        void writes(Expression e) {
            if(auto index=cast(IndexExp)e) return writes(index.e);
            if(auto id=cast(Identifier)e) {
                if(id.meaning && temporary(id.meaning)) return;
                auto key=resolve(id);
                if(!keys.canFind(key)) {
                    keys~=key;
                    env[key].flatten(inputs);
                }
            } else if(auto xs=components(e)) {
                foreach(x;xs) writes(x);
            } else throw new OutsideWalk;
        }
        void scan(CompoundExp block) {
            if(block) foreach(s;block.s) {
                auto e=unscopedStatement(s);
                if(auto d=cast(DefineExp)e) { remember(d.e1); continue; }
                if(auto a=cast(AAssignExp)e) {
                    writes(a.e1);
                    foreach(change;a.replacements) if(temporary(change.previous))
                        locals[change.new_.canonicalSource]=true;
                    link(a.replacements);
                }
                else if(auto b=cast(IteExp)e) { scan(b.then); scan(b.othw); }
                else throw new OutsideWalk;
            }
        }
        scan(block);
        // Keep the direct scalar optimizer for a single accumulator
        // with a literal seed and a simple trip count. A projection
        // from a larger state requires the joint trajectory.
        scalarLoop=keys.length==1 && env[keys[0]].value && inputs[0].kind==K.literal &&
            limit && (limit.kind==K.literal || limit.kind==K.parameter ||
                limit.unitStride && limit.l.kind==K.literal && limit.r.kind==K.literal);
        Form descending;
        if(counter && limit.descending) descending=Form.symbol(K.current,"visitIndex");
        else if(counter) inputs~=first;
        auto c=new Clock(plan.clocks.length,q,inputs,Clock.Source.loop,limit);
        auto body=this;
        body.env=env.dup;
        body.versions=versions.dup;
        enable(c);
        body.bodyClock=c;
        body.scopeTests=null;
        auto slots=c.slots;
        foreach(key;keys) body.env[key]=env[key].rebuild(slots);
        if(counter) body.env[counter.canonicalSource]=Register(descending?descending:slots[0]);
        foreach(s;block.s) body.statement(s);
        Form[] step;
        foreach(key;keys) body.env[key].flatten(step);
        if(counter && !descending) step~=slots[0].plus(delta?delta:Form.lit("1"));
        c.solve(step,descending);
        auto result=c.returned;
        foreach(key;keys) env[key]=env[key].rebuild(result);
        plan.clocks~=c;
        if(!limit || c.trial) hasLoop=true;
    }

    private struct Exit {
        Form gate;
        Register result;
    }

    // Collect disjoint exits and keep only paths still running at each
    // join. A common suffix, including its draws, is translated once.
    // Returns in loop bodies and expression scopes are still rejected.
    bool exits(Expression[] seq,ref Exit[] results) {
        foreach(s;seq) {
            auto e=unscopedStatement(s);
            if(auto ret=cast(ReturnExp)e) {
                if(!ret.e) throw new OutsideWalk;
                auto gate=scopeTests.length==1 && scopeTests[0].yes?
                    scopeTests[0].test:enabled(scopeTests);
                results~=Exit(gate,evaluate(ret.e));
                return true;
            }
            auto branch=cast(IteExp)e;
            if(!branch) { statement(s); continue; }
            bool invert;
            auto test=condition(branch,invert);
            auto a=invert?branch.othw:branch.then, b=invert?branch.then:branch.othw;
            auto yes=fork(test,true), no=fork(test,false);
            auto left=yes.exits(a?a.s:null,results);
            // The arms share a draw schedule but neither can read the
            // other arm's local declarations or replacement records.
            no.scheduleFrom(yes);
            auto right=no.exits(b?b.s:null,results);
            scheduleFrom(no);
            if(left && right) return true;
            if(!left) foreach(k,v;yes.versions) if(v in env) versions[k]=v;
            if(!right) foreach(k,v;no.versions) if(v in env) versions[k]=v;
            foreach(key,ref value;env)
                value=left?no.env[key]:right?yes.env[key]:merge(test,yes.env[key],no.env[key]);
            auto base=scopeTests.length+1;
            if(left) scopeTests=no.scopeTests;
            else if(right) scopeTests=yes.scopeTests;
            else if(yes.scopeTests.length>base || no.scopeTests.length>base) {
                // Both arms can fall through, but at least one has an
                // earlier return. Factor out the shared incoming guards.
                auto active=Form.select(test,enabled(yes.scopeTests[base..$]),
                    enabled(no.scopeTests[base..$]));
                scopeTests~=Guard(active,true);
            }
        }
        return false;
    }

    Register read(FunctionDef fd) {
        if(!fd.body_ || !fd.body_.s.length) throw new OutsideWalk;
        foreach(i,p;fd.params) {
            if(isNumericTy(p.vtype)!=NumericType.ℕt) throw new OutsideWalk;
            auto name=text("arg",i);
            names~=p.getName;
            params~=" (" ~ name ~ " : ℕ)";
            args~=" " ~ name;
            env[p.canonicalSource]=Register(Form.symbol(K.parameter,name,p.getName));
        }
        Exit[] results;
        if(!exits(fd.body_.s,results) || !results.length) throw new OutsideWalk;
        auto result=results[$-1].result;
        foreach_reverse(r;results[0..$-1]) result=merge(r.gate,r.result,result);
        bool affine(Form f, Form x) {
            if(f.kind==K.literal || f is x) return true;
            if(f.kind==K.add) return affine(f.l,x) && affine(f.r,x);
            return f.kind==K.mul && (f.l.kind==K.literal && affine(f.r,x) ||
                f.r.kind==K.literal && affine(f.l,x));
        }
        // A lone affine Bernoulli sum has a direct scalar rule (including
        // finite enumeration and PMFs). Here its whole readout must be the
        // unchanged accumulator. Any transformation or composition needs
        // the full trajectory instead.
        if(scalarLoop && plan.clocks.length==1 && result.value) {
            auto c=plan.clocks[0];
            if(c.limit && c.trial && !c.trial.guards.length && c.trials.length==1)
                foreach(j,r;c.returned) if(r is result.value) {
                    string proof;
                    auto d=c.next[j].increment(c.slots[j],proof);
                    if(affine(d,c.trial.bit) && d.uses(c.trial.bit)) throw new OutsideWalk;
                }
        }
        // A single affine image of a primitive already has a scalar
        // PMF rule. Use the row for joint or nonlinear observations
        // and wherever another draw or loop composes with the sampler.
        foreach(c;plan.clocks) if(c.binomial) {
            if(plan.clocks.length>1 || !result.value || !affine(result.value,c.returned[0]))
                hasLoop=true;
        }
        // Keep the native point, finite mixture and row representations
        // for standalone affine iterations. A random clock or a higher
        // difference in a live field needs the joint trajectory.
        if(!hasLoop) {
            bool basis(Form x) {
                if(x.kind==K.bound) return basis(x.l);
                return x.kind==K.choose || x.kind==K.cut || x.r && (basis(x.l) || basis(x.r));
            }
            bool composed(Register v) {
                if(v.value) return basis(v.value.expand);
                foreach(ref field;v.fields) if(composed(field)) return true;
                return false;
            }
            bool counted;
            foreach(c;plan.clocks) if(c.limit) counted=true;
            if(!hasGeometric && !(counted && composed(result))) throw new OutsideWalk;
            if(!counted && result.value && !hasCoin) throw new OutsideWalk;
        }
        return result;
    }
}

// A readout is independent of the transitions. Lower the original value
// and its solved form in parallel, deriving one projection per leaf.
private struct Field {
    Form value;
    string castEq, projection, mean;
}

private struct Shape {
    string ty, raw, simple, eq;
    Field[] leaves;
    Shape[] children;

    string show(bool expectation) {
        if(!children.length)
            return expectation?leaves[0].mean:leaves[0].value.show;
        string[] parts;
        foreach(ref child;children) parts~=child.show(expectation);
        return "(" ~ parts.join(",") ~ (parts.length==1?",":"") ~ ")";
    }

    static Shape lower(Register v,Expression t,string access="a",Form[]* mapped=null) {
        Shape z;
        if(v.value) {
            auto f=v.value.expand.reduce(z.eq);
            if(mapped) {
                f=(*mapped)[0];
                *mapped=(*mapped)[1..$];
            }
            if(!f.visible) throw new OutsideWalk;
            z.raw=v.value.term;
            z.simple=f.term;
            auto h=f.castProof;
            auto read="(" ~ access ~ " : ℝ)";
            switch(isNumericTy(t)) {
            case NumericType.ℕt: z.ty="ℕ"; break;
            case NumericType.ℤt: z.ty="ℤ"; break;
            case NumericType.ℚt: z.ty="ℚ"; break;
            case NumericType.ℝ: z.ty="ℝ"; break;
            case NumericType.Bool:
                z.ty="Bool";
                if(f.kind==K.bit || f.kind==K.opposite) {
                    z.raw=text("(decide (",z.raw," ≠ 0))");
                    z.simple=f.kind==K.bit?f.name:"(!" ~ f.l.name ~ ")";
                    z.eq=text("(WalkChoice.asBool ",z.simple," ",z.eq,")");
                } else if(f.kind==K.literal && v.value.kind==K.literal && f.number<=Rational(1)) {
                    z.raw=z.simple=f.number.one?"true":"false";
                    z.eq=text("(Eq.refl ",z.simple,")");
                } else {
                    auto bit=v.value.expand.bitProof;
                    z.raw=text("(decide (",z.raw," ≠ 0))");
                    z.simple=text("(decide (",z.simple," ≠ 0))");
                    h=text("(Eq.trans (WalkSelect.castBool ",bit," ",z.eq,") ",h,")");
                    z.eq=text("(WalkSelect.boolean ",bit," ",z.eq,")");
                }
                read="((Bool.toNat " ~ access ~ " : ℕ) : ℝ)";
                break;
            default: throw new OutsideWalk;
            }
            if(z.ty!="ℕ" && z.ty!="Bool") {
                auto coerce="(fun x : ℕ => (x : " ~ z.ty ~ "))";
                z.eq=text("(congrArg ",coerce," ",z.eq,")");
                // Keep the whole expression in ℕ until after evaluation. An
                // expected real type can otherwise distribute a cast over +.
                z.raw=text("((",z.raw," : ℕ) : ",z.ty,")");
                z.simple=text("((",z.simple," : ℕ) : ",z.ty,")");
                if(z.ty!="ℝ") h=text("(Eq.trans (",z.ty=="ℤ"?"castInt":"castRat"," ",f.term,") ",h,")");
            }
            z.leaves=[Field(f,h,"(some " ~ read ~ ")")];
            return z;
        }
        auto ts=t.isTupleTy;
        Expression element;
        if(auto a=cast(ArrayTy)t) element=a.next;
        if(!ts) if(auto vty=cast(VectorTy)t) element=vty.next;
        auto n=v.fields.length;
        if(!n || !element && (!ts || ts.length!=n)) throw new OutsideWalk;
        auto start=element?0:n-1;
        while(start && ts[start-1]==ts[n-1]) --start;
        foreach(i,x;v.fields) {
            string p;
            if(element) p="entry";
            else if(i<start) {
                p=access ~ ".1";
                access~=".2";
            } else p=text("(",access," ⟨",i-start,", of_decide_eq_true rfl⟩)");
            auto child=lower(x,element?element:ts[i],p,mapped);
            if(element) foreach(ref field;child.leaves) {
                field.projection=text("((",access,".2 0 ",i,").bind (fun entry => ",
                    field.projection,"))");
            }
            z.children~=child;
            z.leaves~=child.leaves;
        }
        auto last=z.children[$-1].ty;
        z.ty=text("(Fin ",n-start," → ",last,")");
        z.raw=z.simple="(GeometricScope.nil " ~ last ~ ")";
        z.eq="(Eq.refl " ~ z.simple ~ ")";
        foreach_reverse(i,ref child;z.children) {
            if(i>=start) {
                z.raw=text("(GeometricScope.cons ",child.raw," ",z.raw,")");
                z.simple=text("(GeometricScope.cons ",child.simple," ",z.simple,")");
                z.eq=text("(consEq ",child.eq," ",z.eq,")");
            } else {
                z.ty=text("(",child.ty," × ",z.ty,")");
                z.raw=text("(",child.raw,",",z.raw,")");
                z.simple=text("(",child.simple,",",z.simple,")");
                z.eq=text("(GeometricScope.parallel ",child.eq," ",z.eq,")");
            }
        }
        if(element) {
            z.ty=text("(ℕ × (Fin 1 → ℕ → Option ",last,"))");
            z.raw=text("(GeometricScope.storeRow ",z.raw,")");
            z.simple=text("(GeometricScope.storeRow ",z.simple,")");
            z.eq=text("(congrArg GeometricScope.storeRow ",z.eq,")");
        }
        return z;
    }

    void setMeans(ref string[] means) {
        if(children.length) foreach(ref child;children) child.setMeans(means);
        else {
            leaves[0].mean=means[0];
            means=means[1..$];
        }
    }
}

private struct Export {
    Reader site;
    Shape shape;
    Plan report;
    string original, transfer;
    string[] goals, proofs;

    void moments() {
        import qsym.walkmean : observe;
        string[] means;
        foreach(field;shape.leaves) {
            auto test=text("(fun a : ",shape.ty," => ",field.projection,")");
            auto m=observe(report,shape.simple,test,field.value,field.castEq);
            means~=m.pretty;
            auto d="(source" ~ site.args ~ ").run";
            goals~=text("(Value.mul (Distribution.Atomic.probe ",d," ",test,") ",
                "(Value.inv (massValue ",d,")) = some ",m.result,")");
            proofs~=text("(GeometricScope.expected (translation",site.args,") (total",site.args,
                ") ",test," ",m.proof," rfl)");
        }
        shape.setMeans(means);
    }

    string certificate(bool error,bool success) {
        auto plan=report;
        auto source=site.plan;
        auto args=site.args;
        auto params=site.params;
        auto count=source.clocks.length;
        auto atom="(some (.dirac " ~ shape.simple ~ "))";
        string code=import("model/PSI.lean") ~ "\n" ~ import("model/PSIRecursion.lean") ~
            "\nnamespace QSym.PSIProof\nopen PSI GeometricScope GeometricBind Distribution\n" ~
            "noncomputable section\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n";
        foreach(i,c;source.clocks) if(c.primitive) {
            code~=text("theorem samplerSafe",i," : errorPr (PSI.geometric (some (1 - (",
                c.param," : ℝ)))).run = some 0 :=\n  GeometricPrimitive.no_error ",c.param,
                " (valid ",c.checked,") _ rfl\n#qsym_check_axioms samplerSafe",i,"\n");
        }
        foreach(i,c;source.clocks) if(c.binomial) {
            code~=text("theorem samplerSafe",i," (n : ℕ) : errorPr (PSI.binomial (some (n : ℝ)) (some (",
                c.param," : ℝ))).run = some 0 :=\n  WalkBinomialPrimitive.no_error n ",c.param,
                " (valid ",c.checked,")\n#qsym_check_axioms samplerSafe",i,"\n");
        }
        string proof="(GeometricScope.point " ~ shape.eq ~ ")";
        foreach_reverse(i;0..count+1) {
            string binders=params, use=args, solved=args;
            foreach(c;source.clocks[0..i]) {
                binders~=text(" (",c.binder," : ",c.stateType,")");
                use~=" " ~ c.binder;
                solved~=" " ~ c.state;
            }
            auto name=i?text("stage",i):"source";
            code~=text("noncomputable def ",name,binders," : Program ",shape.ty," :=\n  ");
            if(i==count) {
                code~="ret (some " ~ shape.raw ~ ")\n";
                continue;
            }
            auto c=source.clocks[i];
            auto next=text("stage",i+1);
            auto value=c.coin && c.guard?"(" ~ c.binder ~ ".toNat)":c.binder;
            code~=text("sample ",c.source," (fun ",c.binder," => ",next,use," ",value,")\n");
            auto k=text("(fun ",c.binder," : ",c.stateType," => (",next,solved," ",c.binder,").run)");
            proof=source.stepProof(i,k,source.series(original,i+1),proof);
        }
        if(transfer) proof=text("(Same.trans ",proof," ",transfer,")");
        auto d="(source" ~ args ~ ").run";
        auto r="(reduced" ~ args ~ ")";
        auto a="(answer" ~ args ~ ")";
        string coefficients;
        auto answer=plan.display(atom,coefficients);
        code~=text("noncomputable def reduced",params," : C ",shape.ty," :=\n  ",plan.series(atom),
            "\nnoncomputable def answer",params," : C ",shape.ty," :=\n  ",answer,
            "\ntheorem translation",params," : Same ",d," ",r," :=\n  ",proof,
            "\n#qsym_check_axioms translation\ntheorem answer_eq",params," : ",r," = ",a," :=\n  ",coefficients,
            "\n#qsym_check_axioms answer_eq\ntheorem sourceSound",params," : Same ",d," ",a," :=\n  ",
            "Same.trans (translation",args,") (Same.congr _ _ (answer_eq",args,"))",
            "\n#qsym_check_axioms sourceSound\ntheorem total",params," : massValue ",r,
            " = some 1 :=\n  ",plan.mass,"\n#qsym_check_axioms total\n");
        if(error) {
            auto test="(fun _ : " ~ shape.ty ~ " => some (0 : ℝ))";
            string h="rfl";
            foreach_reverse(i,c;plan.clocks) if(plan.live[i])
                h=c.fixed(plan.series(atom,i+1),test,"0",h);
            code~=text("theorem reportedError",params," : errorPr (PSI.draw (source",args,")).run = some 0 :=\n",
                "  GeometricScope.noFault ",d," ",r," (translation",args,") ",h,"\n");
        } else if(success) {
            code~=text("theorem reported",params," : Same (successes (PSI.draw (source",args,"))).run ",
                a," :=\n  successful (sourceSound",args,")\n");
        } else {
            code~=text("theorem reported",params," : Normalized ",d," ",a," :=\n",
                "  normalized (sourceSound",args,") (seriesMass (answer_eq",args,") (total",args,"))\n");
        }
        code~=error?"#qsym_check_axioms reportedError\n":"#qsym_check_axioms reported\n";
        if(goals.length) {
            auto term=proofs[$-1];
            foreach_reverse(h;proofs[0..$-1]) term=text("(And.intro ",h,"\n    ",term,")");
            code~=text("theorem expected",params," :\n    ",goals.join(" ∧\n    ")," :=\n  ",term,
                "\n#qsym_check_axioms expected\n");
        }
        return code ~ "end\nend QSym.PSIProof\n";
    }
}

string walkView(FunctionDef fd,bool raw,bool expectation,bool error,bool success,string path) {
    try {
        Export work;
        auto value=work.site.read(fd);
        try {
            if(work.site.plan.hiddenCount) throw new OutsideWalk;
            work.shape=Shape.lower(value,fd.ret);
        }
        catch(OutsideWalk) {
            Form[] rawFields;
            value.flatten(rawFields);
            work.site.plan.refine(rawFields);
            work.shape=Shape.lower(value,fd.ret);
        }
        Form[] fields;
        foreach(field;work.shape.leaves) fields~=field.value;
        auto names=work.site.names ~ fd.retNames;
        work.site.plan.schedule(fields,names);
        work.original="(some (.dirac " ~ work.shape.simple ~ "))";
        import qsym.walkmarginal : marginal;
        string pointOf(Form[] values) {
            auto outShape=Shape.lower(value,fd.ret,"a",&values);
            return "(some (.dirac " ~ outShape.simple ~ ") : C " ~ outShape.ty ~ ")";
        }
        work.report=marginal(work.site.plan,fields,&pointOf,names,work.transfer);
        if(work.transfer) {
            auto projected=Shape.lower(value,fd.ret,"a",&fields);
            projected.eq=work.shape.eq;
            projected.raw=work.shape.raw;
            work.shape=projected;
        }
        if(expectation && !error) work.moments();
        if(path.length) {
            import qsymlean : checkAndWrite;
            checkAndWrite(path,work.certificate(error,success));
        }
        if(error) return "0";
        auto axis=fd.retNames.join(",");
        auto label=axis ~ (work.site.names.length?"|" ~ work.site.names.join(","):"");
        auto result=work.shape.show(expectation);
        if(expectation) return (raw?"":"𝔼[" ~ label ~ "] = ") ~ result;
        auto point=(value.value?"δ(" ~ result ~ ")":"δ" ~ result);
        auto law=work.report.law(point ~ (success?"":"[" ~ axis ~ "]"));
        return (success || raw?"":"p[" ~ label ~ "] = ") ~ law;
    } catch(OutsideWalk) {
        return null;
    }
}
import ast.declaration,ast.expression,ast.type;
