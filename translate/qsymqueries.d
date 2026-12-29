module qsymqueries;

import ast.declaration : Declaration;
import ast.expression : CompoundExp, Expression, ForExp;

struct VisitLoop {
    CompoundExp body;
    int count;
    Declaration index;
    string[] values;

    // Include immutable top-level literal bounds, using the same endpoint and stride
    // conventions as ordinary short loops. A computed bound can have
    // effects, so leave it to the ranked evaluator.
    static VisitLoop range(ForExp f) {
        import ast.expression : LiteralExp, Identifier;
        import ast.type : isNumericTy, NumericType;
        import ast.semantic_ : typeForDecl;
        import qsymshape : shortRangeCount;
        import std.conv : text, to;
        import util : ℤ;
        auto r=f.aggr.isRange;
        if(!r || !f.loopVar) return VisitLoop.init;
        auto t=isNumericTy(typeForDecl(f.loopVar));
        if(t!=NumericType.ℕt && t!=NumericType.ℤt && t!=NumericType.Bool) return VisitLoop.init;
        auto loop=VisitLoop(f.bdy,0,f.loopVar);
        loop.count=shortRangeCount(r,(Expression x,out size_t n) {
            if(auto id=cast(Identifier)x) x=id.getInitializer();
            if(!cast(LiteralExp)x) return false;
            auto k=x.asIntegerConstant();
            if(!k || k.get()<0 || k.get()>size_t.max) return false;
            n=k.get().to!size_t;
            return true;
        },(ℤ i) {
            loop.values~=t==NumericType.Bool ? (i==0?"false":"true") :
                t==NumericType.ℕt ? text("(",i<0?ℤ(0):i," : ℕ)") : text("(",i," : ℤ)");
        });
        return loop.count<0 ? VisitLoop.init : loop;
    }
}

// A finite visit is identified by the lexical site and its enclosing
// iteration numbers. Bound total replay work, not each nesting level
// separately. Larger or data-dependent schedules retain ranked callbacks.
struct VisitPlan {
    VisitLoop[Expression] loops;
    bool hasRange;
    size_t[] path;
    bool branching;

    static VisitPlan build(Expression root) {
        import ast.declaration : FunctionDef;
        import ast.expression : CallExp, LambdaExp, LiteralExp, WhileExp, IteExp, RepeatExp;
        import ast.semantic_ : BuiltIn, isBuiltInCall;
        import qsymshape : loopUnrollThreshold;
        VisitPlan plan;
        size_t budget=loopUnrollThreshold;
        bool dynamic;
        bool scan(Expression e, size_t visits) {
            if(!e || cast(LambdaExp)e || cast(FunctionDef)e) return false;
            if(auto r=cast(RepeatExp)e) {
                bool bounds=scan(r.num,visits);
                if(cast(LiteralExp)r.num) if(auto n=r.num.asIntegerConstant()) {
                    if(n.get()<=loopUnrollThreshold) {
                        auto count=n.get()<=0?0:cast(int)n.get();
                        if(scan(r.bdy,visits>loopUnrollThreshold?visits:visits*count)) {
                            plan.loops[r]=VisitLoop(r.bdy,count);
                            return true;
                        }
                        return bounds;
                    }
                }
                if(scan(r.bdy,visits)) dynamic=true;
                return bounds;
            }
            if(auto f=cast(ForExp)e) {
                auto loop=VisitLoop.range(f);
                if(loop.body) {
                    if(!scan(loop.body,visits>loopUnrollThreshold?visits:visits*loop.count)) return false;
                    plan.loops[f]=loop;
                    plan.hasRange=true;
                    return true;
                }
            }
            bool found;
            if(auto call=cast(CallExp)e) {
                auto op=isBuiltInCall(call);
                found=op==BuiltIn.Expectation || op==BuiltIn.Marginal;
                if(found) {
                    if(visits>budget) dynamic=true;
                    else budget-=visits;
                }
            }
            foreach(x;e.components) found|=scan(x,visits);
            if(found && cast(IteExp)e) plan.branching=true;
            if(found && (cast(WhileExp)e || cast(ForExp)e)) dynamic=true;
            return found;
        }
        scan(root,1);
        return dynamic?VisitPlan.init:plan;
    }
}

// An ordinal identifies the same visit across all paths that reach a query.
struct QueryVisit{
    Expression loop;
    string ordinal;
    string delegate(string[Declaration]) reached;
    Expression part;
    bool prior;
}

// Capitalized PSI queries inspect the joint distribution at a source program
// point. A draw already present in the environment must be integrated out.
mixin template QQueries(){
    import qsymqueries : QueryVisit, VisitPlan, VisitLoop;
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : BuiltIn, isBuiltInCall;
    import std.conv : text;
    import std.exception : enforce;
    private struct QueryFrame{
        FunctionDef function_;
        Env input;
        bool reachingQuery;
        QueryVisit[] visits;
        QueryStage[] stages;
        VisitPlan plan;
        string[immutable(size_t)[]][CallExp] prefixes;
        string[] binders, arguments;
        string bindPrefixes(string body) {
            foreach_reverse(i,b;binders) body=b~body~")("~arguments[i]~")";
            return body;
        }
    }
    private QueryFrame queryFrame;

    // Evaluate the prefix that reaches a particular query. Its result is the
    // joint distribution of the query argument at that program point. The
    // ordinary evaluator supplies the effects of preceding operands.
    private string queryJoint(CallExp call, Expression element,string elementName,QueryVisit[] targets=null){
        // Replay starts at scope entry. A guard on the path which asked
        // for this query need not hold on the other paths in its joint.
        auto savedRankFacts=rankFacts;
        rankFacts=null;
        scope(exit) rankFacts=savedRankFacts;
        bool contains(Expression e){ return containsInScope(e, (c)=>c is call); }
        auto requested=queryFrame.plan.path;
        queryFrame.plan.path=null;
        scope(exit) queryFrame.plan.path=requested;
        auto enclosing=queryFrame.visits;
        queryFrame.visits=null;
        scope(exit) queryFrame.visits=enclosing;
        auto previous=answerType;
        answerType=elementName;
        scope(exit) answerType=previous;
        auto currentOperands=methodOperands;
        methodOperands=null;
        scope(exit) methodOperands=currentOperands;
        auto outerResult=stateAnswer;
        stateAnswer=element;
        scope(exit) stateAnswer=outerResult;
        auto reaching=queryFrame.reachingQuery;
        queryFrame.reachingQuery=true;
        scope(exit) queryFrame.reachingQuery=reaching;

        string visit(Expression e, Env env){
            if(e is call){
                if(!hasReceiverCall(call.arg)) return exprAs(call.arg,element,env);
                return stateValue(call.arg,env,(string v,Env after)=>
                    point(coerceValue(v,call.arg.type,element,after)));
            }

            string inBlock(Expression[] seq,Env scopeEnv){
                size_t i;
                while(i<seq.length && !contains(seq[i])) ++i;
                enforce(i<seq.length,text("query outside its function body at ",call.loc));
                return statements(seq[0..i],scopeEnv,element,(Env inner)=>visit(seq[i],inner));
            }
            foreach(target;targets) if(e is target.loop){
                auto stop=QueryVisit(e,target.ordinal,(Env current)=>visit(target.part,current),target.part);
                return iterationStatement(e,env,element,(_)=>reject(elementName),stop);
            }
            if(auto loop=e in queryFrame.plan.loops)
                return visitLoop(*loop,loopEntry(loop.body,env),element,
                    (Env live)=>visit(loop.body,live),requested[queryFrame.plan.path.length]);
            if(auto repeat=cast(RepeatExp)e){
                if(contains(repeat.num)) return visit(repeat.num,env);
                if(smallRepeat(repeat)==1) return visit(repeat.bdy,loopEntry(repeat.bdy,env));
            }
            if(auto b=cast(CompoundExp)e) return inBlock(b.s,enterBlock(b,env));
            if(auto le=cast(LetExp)e) return inBlock(le.s.s~le.e,env);
            if(auto r=cast(ReturnExp)e) return visit(r.e,env);
            if(auto d=cast(DefineExp)e) return visit(d.e2,env);
            if(auto a=cast(AssignExp)e){
                if(contains(a.e2)) return visit(a.e2,env);
                return stateValue(a.e2,env,(string _,Env after)=>visit(a.e1,after));
            }
            if(auto a=cast(TypeAnnotationExp)e) return visit(a.e,env);
            if(auto a=cast(AssertExp)e) return visit(a.e,env);
            if(auto o=cast(ObserveExp)e) return visit(o.e,env);
            if(auto u=cast(AUnaryExp)e) return visit(u.e,env);
            if(auto f=cast(FieldExp)e) return visit(f.e,env);

            string guarded(string test,bool whenTrue,string reached){
                auto absent=reject(elementName);
                return "(if "~test~" then "~(whenTrue?reached:absent)~
                    " else "~(whenTrue?absent:reached)~")";
            }
            if(auto i=cast(IteExp)e){
                if(contains(i.cond)) return visit(i.cond,env);
                auto left=contains(i.then);
                return stateValue(i.cond,env,(string v,Env after)=>guarded(v,left,visit(left?i.then:i.othw,after)));
            }
            if(auto b=cast(ABinaryExp)e){
                if(contains(b.e1)) return visit(b.e1,env);
                return stateValue(b.e1,env,(string v,Env after){
                    auto next=visit(b.e2,after);
                    if(cast(AndThenExp)b || cast(AndThenAssignExp)b) return guarded(v,true,next);
                    if(cast(OrElseExp)b || cast(OrElseAssignExp)b) return guarded(v,false,next);
                    return next;
                });
            }
            if(auto c=cast(CallExp)e){
                if(contains(c.e)) return visit(c.e,env);
                // Builtin calls have no runtime callee value.
                if(isBuiltInCall(c)) return visit(c.arg,env);
                return stateValue(c.e,env,(string _,Env after)=>visit(c.arg,after));
            }
            Expression[] operands;
            if(auto f=cast(ForExp)e) if(auto r=f.aggr.isRange){
                operands=[r.left,r.right];
                if(r.step) operands~=r.step;
            }
            if(auto t=cast(TupleExp)e) operands=t.e;
            if(auto v=cast(VectorExp)e) operands=v.e;
            if(auto i=cast(IndexExp)e) operands=[i.e,i.a];
            if(auto sl=cast(SliceExp)e) operands=[sl.e,sl.l,sl.r];
            string ordered(size_t i,Env current){
                if(contains(operands[i])) return visit(operands[i],current);
                return stateValue(operands[i],current,(string _,Env after)=>ordered(i+1,after));
            }
            if(operands.length) return ordered(0,env);
            throw new Exception(text("query inside ",e.kind," at ",call.loc,
                " needs an explicit inference scope"));
        }
        return visit(queryFrame.function_.body_,queryFrame.input);
    }

    // Execute the prefix through the last completed visit, then resume
    // either at the next query or at loop exit. Replay is from the scope
    // entry, so the joint includes all paths that reach this visit.
    private string visitLoop(VisitLoop loop,Env input,Expression resultType,string delegate(Env) next,
                             size_t stop=size_t.max) {
        auto b=loop.body;
        auto outer=queryFrame.plan.path;
        string step(size_t i,Env before) {
            auto saved=queryFrame.plan.path;
            scope(exit) queryFrame.plan.path=saved;
            if(i==loop.count) {
                queryFrame.plan.path=outer;
                return next(loopExit(b,input,before));
            }
            queryFrame.plan.path=outer~i;
            import ast.semantic_ : typeForDecl;
            auto here=enterBlock(b,before);
            foreach(d;b.blscope_.splitVars) if(auto v=splitValue(d.splitFrom,before))
                here[d]=coerceValue(v,typeForDecl(i?d:d.splitFrom),typeForDecl(d),before);
            if(loop.index) here[loop.index]=loop.values[i];
            if(i==stop) return next(here);
            return statements(b.s,here,resultType,(Env live){
                auto after=before.dup;
                foreach(d,old;before) if(auto v=d in live) after[d]=*v;
                foreach(d;b.blscope_.splitVars) foreach(out_;b.blscope_.mergedVars)
                    if(out_.getId==d.getId && !out_.isDerivedFrom(d))
                        if(auto v=splitValue(out_,live)) {
                            auto back=coerceValue(v,typeForDecl(out_),typeForDecl(d),live);
                            after[d]=after[d.splitFrom]=back;
                        }
                return step(i+1,after);
            });
        }
        return step(0,input);
    }

    private string returnBeforeQuery(ReturnExp r, Expression queryType, Env env){
        // A completed return cannot reach the later query. Its expression
        // can still produce an assertion error or diverge.
        auto absent=reject(typeName(queryType,env));
        if(!r.e) return absent;
        if(hasReceiverCall(r.e)) return stateValue(r.e,env,(string _,Env after)=>absent);
        auto ret=queryFrame.function_.ret;
        return sequence(exprAs(r.e,ret,env),typeName(ret,env),answerType,(_)=>absent);
    }

    private struct LoopSite{
        CallExp call;
        Expression part;
        size_t block;
        size_t depth;
        LoopGroup child;
    }

    private static class LoopGroup{
        Expression loop;
        LoopSite[] sites;
        size_t[CallExp] index;
        size_t blocks;
        void add(LoopSite site){
            if(site.call in index) return;
            index[site.call]=sites.length;
            sites~=site;
        }
    }

    private struct QueryStage{
        LoopGroup group;
        size_t block;
        string previous;
    }

    // Each direct query is one event in this loop visit. An entire inner
    // loop is another event, including all the visits to its body. Range
    // bounds are evaluated once before entering that inner loop.
    private LoopGroup loopGroup(Expression loop){
        auto g=new LoopGroup;
        g.loop=loop;
        void collect(Expression e,Expression part){
            if(!e || cast(LambdaExp)e || cast(FunctionDef)e) return;
            if(cast(WhileExp)e || cast(ForExp)e || cast(RepeatExp)e){
                if(auto r=cast(RepeatExp)e){
                    collect(r.num,part);
                    auto count=smallRepeat(r);
                    if(count>=0){
                        if(count) collect(r.bdy,part);
                        return;
                    }
                }
                if(auto f=cast(ForExp)e) if(auto range=f.aggr.isRange){
                    collect(range.left,part);
                    collect(range.right,part);
                    collect(range.step,part);
                }
                auto child=loopGroup(e);
                if(child.sites.length){
                    auto block=g.blocks++;
                    foreach(site;child.sites) g.add(LoopSite(site.call,part,block,site.depth+1,child));
                }
                return;
            }
            if(auto a=cast(AssignExp)e){
                collect(a.e2,part);
                collect(a.e1,part);
            }else foreach(c;e.components) collect(c,part);
            if(isScopeQuery(e)) g.add(LoopSite(cast(CallExp)e,part,g.blocks++,1));
        }
        if(auto w=cast(WhileExp)loop){ collect(w.cond,w.cond); collect(w.bdy,w.bdy); }
        else if(auto r=cast(RepeatExp)loop) collect(r.bdy,r.bdy);
        else { auto body=(cast(ForExp)loop).bdy; collect(body,body); }
        return g;
    }

    // Store callbacks with their own argument domains. Earlier events in
    // this visit, or any event in an earlier visit, use a predecessor of its
    // rank. Only a query in the current inner loop reads its inner stage.
    private string visitedQueryJoint(CallExp call,Expression element,string elementName,Env current){
        if(queryFrame.plan.path.length) {
            auto path=queryFrame.plan.path.idup;
            if(auto sites=call in queryFrame.prefixes) if(auto saved=path in *sites) return *saved;
            auto joint=queryJoint(call,element,elementName);
            // A carrier can mention local dimensions, which have no
            // binding at function entry. Keep these joints in place.
            foreach(_;element.freeIdentifiers) return joint;
            // A query can be unreachable. Share the joint as a function,
            // preserving partiality until the particular visit is reached.
            auto prefix=fresh();
            queryFrame.binders~="(λ("~prefix~":Unit→"~kernelType(elementName)~").";
            queryFrame.arguments~="λ("~fresh()~":Unit)."~joint;
            return queryFrame.prefixes[call][path]=prefix~"(())";
        }
        auto here=queryFrame.visits;
        if(!here.length) return queryJoint(call,element,elementName);
        string[] indices;
        foreach(v;here) indices~=v.ordinal;
        auto stages=queryFrame.stages;
        if(stages.length && stages[0].group.loop is here[0].loop){
            foreach(level,stage;stages){
                auto slot=call in stage.group.index;
                enforce(level<here.length && stage.group.loop is here[level].loop && slot !is null,
                    text("query has no slot in its enclosing loop at ",call.loc));
                if(here[level].prior || stage.group.sites[*slot].block!=stage.block || level+1==here.length){
                    auto cb=argAt(stage.previous,*slot,stage.group.sites.length);
                    return cb~"("~pack(indices[level..$])~")";
                }
            }
            throw new Exception(text("query visit has no preceding stage at ",call.loc));
        }

        auto outer=loopGroup(here[0].loop);
        queryFrame.stages=null;
        scope(exit) queryFrame.stages=stages;
        string solve(LoopGroup group,size_t wanted,QueryVisit[] prefix,string[] input){
            auto previous=fresh(), result=fresh();
            string[] types,seeds,callbacks;
            foreach(site;group.sites){
                auto arg=isBuiltInCall(site.call)==BuiltIn.Expectation?ℝ():site.call.arg.type;
                auto name=typeName(arg,current), n=fresh();
                string[] fields,args;
                foreach(i;0..site.depth){ fields~="ℕ"; args~=argAt(n,i,site.depth); }
                auto domain=packType(fields);
                types~="("~domain~"→"~kernelType(name)~")";
                seeds~="(λ("~n~":"~domain~")."~reject(name)~")";
                auto enclosing=queryFrame.stages;
                queryFrame.stages=enclosing~QueryStage(group,site.block,previous);
                scope(exit) queryFrame.stages=enclosing;
                auto visits=prefix~QueryVisit(group.loop,args[0],null,site.part);
                auto joint=site.child?solve(site.child,site.child.index[site.call],visits,args[1..$]):
                    queryJoint(site.call,arg,name,visits);
                callbacks~="(λ("~n~":"~domain~")."~joint~")";
            }
            auto type=packType(types);
            auto enough=group.blocks==1?input[0]~"+1":text("(",input[0],"*",group.blocks,"+",group.sites[wanted].block+1,")");
            auto stage=callbackStage(previous,pack(callbacks),type,pack(seeds),enough);
            return "bindD("~stage~",λ("~result~":"~type~")."~argAt(result,wanted,group.sites.length)~"("~pack(input)~"))";
        }
        auto slot=call in outer.index;
        enforce(slot !is null,text("missing loop query site at ",call.loc));
        return solve(outer,*slot,null,indices);
    }

    private string queryValue(CallExp call, Env current,string delegate(string,Env) next){
        auto kind=isBuiltInCall(call);
        if(kind!=BuiltIn.Expectation && kind!=BuiltIn.Marginal) return null;
        auto element=kind==BuiltIn.Expectation?ℝ():call.arg.type;
        auto elementName=typeName(element,current);
        auto joint=visitedQueryJoint(call,element,elementName,current);
        auto jointName=fresh();
        string summary;
        if(kind==BuiltIn.Marginal){
            // PSI normalization includes the mass of error outcomes.
            summary="scaleD(1/massD("~jointName~"),"~jointName~")";
        }else{
            auto d=successPart(jointName,elementName);
            auto x=fresh();
            auto mass="massD("~d~")";
            summary="(massD(weightD(λ("~x~":ℝ)."~x~","~d~"))/"~mass~")";
            if(tagged)
                summary="(if "~mass~"=0 then "~fault("ℝ")~" else "~point(summary)~")";
        }
        summary="(λ("~jointName~":"~kernelType(elementName)~")."~summary~")("~joint~")";
        // The actual evaluation of the query argument still affects the outer
        // distribution (failure, observations and nontermination all persist).
        return stateValue(call.arg,current,(string _,Env after){
            if(tagged && kind==BuiltIn.Expectation)
                return next?sequence(summary,"ℝ",answerType,(string x)=>next(x,after)):summary;
            return next?next(summary,after):point(summary);
        });
    }

    private string queryExpression(CallExp call,Env env){
        return queryValue(call,env,null);
    }
}
