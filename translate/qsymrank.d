module qsymrank;

// Record uses of the actual fixed-point variable during elaboration so that
// callbacks, lexical aliases and inlined declarations cannot hide an escape.
mixin template QRank(){
    import ast.declaration, ast.expression, ast.type;

    private string sourceStage;

    // Each residual source binder gets its own finite unfolding depth.
    // Store even higher-order approximations in Diracs until they are used.
    private string sourceFixed(string self,string body,string element,string domain=null,string functionType=null){
        auto t=domain?(functionType?functionType:"("~domain~"→"~kernelType(element)~")"):kernelType(element);
        if(!sourceStage) return "(μ₀("~self~":"~t~")."~body~")";
        if(!domain){
            // A raw distribution binder uses the strict iterateBody operation.
            // A missing intermediate distribution makes the next stage missing.
            auto result=fresh();
            return "bindD("~callbackStage(self,body,t,reject(element),sourceStage)~",λ("~result~":"~t~")."~result~")";
        }
        auto input=fresh();
        return "(λ("~input~":"~domain~")."~stagedCall(self,body,t,element,domain,sourceStage,input)~")";
    }


    // A finite source tree may inspect the normalized error probability
    // of its recursion. If its only question is whether that probability
    // crosses a rational boundary, the result is constant within each
    // interval and can have a separate value on each boundary.
    private bool finiteInspection(FunctionDef fd,Env env,out string seedError){
        import ast.semantic_ : isPreludeCall;
        import astopt : noCheck;
        if(!fd.body_) return false;
        import qsym.number : Rational;
        import std.algorithm : sort, all;
        auto one=Rational(1);
        Rational commonWeight;
        Rational[string] boundaries;
        CoinWeights coin(Expression e){
            auto c=cast(CallExp)rankArgument(e);
            return c && isPreludeCall(c)=="flip" ? coinWeights(c.arg) : CoinWeights.init;
        }
        bool arithmetic(Expression e){
            e=rankArgument(e);
            if(cast(LiteralExp)e) return true;
            if(auto u=cast(UMinusExp)e) return arithmetic(u.e);
            if(auto a=cast(TypeAnnotationExp)e)
                return isSubtype(a.e.type,a.type) && arithmetic(a.e);
            auto b=cast(ABinaryExp)e;
            return b && (cast(AddExp)b || cast(SubExp)b || cast(MulExp)b || cast(DivExp)b)
                && arithmetic(b.e1) && arithmetic(b.e2);
        }
        bool numericConstant(Expression e,out Rational value){
            if(!arithmetic(e) || !isSubtype(e.type,ℝ())) return false;
            auto scalar=observedScalar(e,env);
            if(!scalar.term || !scalar.constant) return false;
            value=scalar.value;
            return true;
        }
        string atom(Expression e){
            e=rankArgument(e);
            if(auto id=cast(Identifier)e){
                if(!id.meaning) return null;
                foreach(i,p;fd.params)
                    if(isEqual(p.vtype,fd.ret,null) && id.meaning.isDerivedFrom(p)) return text("@",i);
                return null;
            }
            Rational r;
            return fd.ret is ℝ() && numericConstant(e,r) ? r.toString : null;
        }
        string returnedAtom(Expression e){
            auto r=cast(ReturnExp)unscopedStatement(e);
            return r ? atom(r.e) : null;
        }
        bool selfReturn(Expression e){
            auto ret=cast(ReturnExp)unscopedStatement(e);
            if(!ret) return false;
            auto c=cast(CallExp)rankArgument(ret.e);
            if(!c || c.isSquare) return false;
            auto name=cast(Identifier)c.e;
            if(!name || !name.meaning || name.meaning.canonicalSource !is fd) return false;
            Expression[] args;
            if(fd.isTuple){
                auto tuple=cast(TupleExp)rankArgument(c.arg);
                if(!tuple) return false;
                args=tuple.e;
            }else args=[c.arg];
            if(args.length!=fd.params.length) return false;
            foreach(i,p;fd.params){
                auto id=cast(Identifier)rankArgument(args[i]);
                if(!id || !id.meaning || !id.meaning.isDerivedFrom(p)) return false;
            }
            return true;
        }
        bool errorRatio(Expression e,out Rational recursiveWeight){
            auto err=cast(CallExp)rankArgument(e);
            if(!err || inferenceName(err,env)!="errorPr") return false;
            auto infer=cast(CallExp)rankArgument(err.arg);
            if(!infer || inferenceName(infer,env)!="infer") return false;
            auto callback=cast(LambdaExp)rankArgument(infer.arg);
            if(!callback || !callback.fd || callback.fd.params.length || !callback.fd.body_ || !isEqual(callback.fd.ret,fd.ret,null)) return false;
            auto seq=callback.fd.body_.s;
            if(seq.length!=2) return false;
            auto anchor=cast(IteExp)unscopedStatement(seq[0]);
            if(!anchor || !coin(anchor.cond).interior || !anchor.then || anchor.then.s.length!=1 ||
                (anchor.othw && anchor.othw.s.length)) return false;
            auto arm=anchor.then.s[0];
            auto first=coin(anchor.cond).chance;
            if(returnedAtom(arm) && selfReturn(seq[1])) recursiveWeight=one-first;
            else if(selfReturn(arm) && returnedAtom(seq[1])) recursiveWeight=first;
            else return false;
            return true;
        }
        // Bindings here are immutable and assigned at function entry. The
        // program checker may split their declarations when it enters an arm.
        Rational[Declaration] aliases;
        auto sequence=fd.body_.s;
        while(sequence.length){
            auto decl=cast(DefineExp)unscopedStatement(sequence[0]);
            if(!decl) break;
            auto name=cast(Identifier)decl.e1;
            Rational w;
            if(!name || !name.meaning || !errorRatio(decl.e2,w)) return false;
            aliases[name.meaning]=w;
            sequence=sequence[1..$];
        }
        bool ratio(Expression e,out Rational w){
            if(auto id=cast(Identifier)rankArgument(e)){
                if(id.meaning) foreach(origin,weight;aliases)
                    if(id.meaning.isDerivedFrom(origin)){ w=weight; return true; }
                return false;
            }
            return errorRatio(e,w);
        }
        // Positive anchors all agree on the zero test. For nonzero
        // boundaries, keep one common normalization throughout the body.
        bool test(Expression e,Rational observation,out bool yes){
            auto cmp=cast(ABinaryExp)rankArgument(e);
            if(!cmp) return false;
            Rational w,bound;
            bool left=ratio(cmp.e1,w);
            if(left ? !numericConstant(cmp.e2,bound) : !numericConstant(cmp.e1,bound) || !ratio(cmp.e2,w))
                return false;
            if(!bound.zero){
                if(!commonWeight.zero && w!=commonWeight) return false;
                commonWeight=w;
            }
            boundaries[bound.toString]=bound;
            auto order=left?observation.opCmp(bound):bound.opCmp(observation);
            if(cast(EqExp)cmp) yes=order==0;
            else if(cast(NeqExp)cmp) yes=order!=0;
            else if(cast(LtExp)cmp) yes=order<0;
            else if(cast(LeExp)cmp) yes=order<=0;
            else if(cast(GtExp)cmp) yes=order>0;
            else if(cast(GeExp)cmp) yes=order>=0;
            else return false;
            return true;
        }
        struct Flow {
            Rational continues, fails;
            Rational[string] returns;
        }
        auto onward=Flow(one);
        void add(ref Flow total,Flow part,Rational factor){
            if(factor.zero) return;
            total.continues=total.continues+factor*part.continues;
            total.fails=total.fails+factor*part.fails;
            foreach(x,w;part.returns)
                total.returns[x]=total.returns.get(x,Rational.init)+factor*w;
        }
        // Retain the whole finite outcome law. When both candidates solve
        // the equation, a scalar mass comparison would lose their atoms.
        bool analyze(Expression e,Rational observation,out Flow result){
            e=unscopedStatement(e);
            if(auto block=cast(CompoundExp)e){
                result=onward;
                foreach(stmt;block.s){
                    Flow next;
                    if(!analyze(stmt,observation,next)) return false;
                    auto reached=result.continues;
                    result.continues=Rational.init;
                    add(result,next,reached);
                }
            }else if(auto i=cast(IteExp)e){
                Flow left,right=onward;
                if(!analyze(i.then,observation,left) || (i.othw && !analyze(i.othw,observation,right))) return false;
                auto weights=coin(i.cond);
                if(weights.interior){
                    add(result,left,weights.chance);
                    add(result,right,one-weights.chance);
                }else{
                    bool yes;
                    if(!test(i.cond,observation,yes)) return false;
                    result=yes?left:right;
                }
            }else if(auto a=cast(AssertExp)e){
                if(!isTrue(a.e) && !isFalse(a.e)) return false;
                result=noCheck || isTrue(a.e)?onward:Flow(Rational.init,one);
            }else if(auto o=cast(ObserveExp)e){
                bool yes;
                if(isTrue(o.e) || isFalse(o.e)) result=isTrue(o.e)?onward:Flow.init;
                else if(test(o.e,observation,yes)) result=yes?onward:Flow.init;
                else return false;
            }else if(auto forget=cast(ForgetExp)e){
                if(forget.val) return false;
                result=onward;
            }else if(auto key=returnedAtom(e)){
                result.returns[key]=one;
            }else return false;
            return true;
        }
        auto rest=new CompoundExp(sequence);
        Flow initial;
        Rational zero;
        if(!analyze(rest,zero,initial) || !initial.continues.zero || !boundaries.length) return false;
        if(commonWeight.zero) commonWeight=one/Rational(2);
        Rational[] cuts=[zero,commonWeight];
        foreach(b;boundaries) if(zero<b && b<commonWeight) cuts~=b;
        sort(cuts);
        auto probes=cuts.dup;
        foreach(i;1..cuts.length) probes~=(cuts[i-1]+cuts[i])/Rational(2);

        Rational success(Flow f){
            Rational s;
            foreach(w;f.returns) s=s+w;
            return s;
        }
        Rational read(Flow f){
            return commonWeight*f.fails/(one-commonWeight+commonWeight*(success(f)+f.fails));
        }
        bool below(Flow a,Flow b){
            if(a.fails>b.fails) return false;
            foreach(key,w;a.returns) if(w>b.returns.get(key,Rational.init)) return false;
            return true;
        }
        // A fixed observation must occur as the image of one of the
        // intervals or singleton boundaries. Evaluate the body again at
        // that exact image to account for open and closed endpoints.
        Flow[] fixed;
        bool[string] seen;
        foreach(probe;probes){
            Flow f;
            if(!analyze(rest,probe,f) || !f.continues.zero) return false;
            auto value=read(f);
            if(value.toString in seen) continue;
            seen[value.toString]=true;
            Flow actual;
            if(!analyze(rest,value,actual) || !actual.continues.zero) return false;
            if(read(actual)==value) fixed~=actual;
        }
        if(!fixed.length) throw new Exception("this recursive error test has no subprobability fixed point");
        foreach(f;fixed) if(fixed.all!(g=>below(f,g))){
            // Give the real body a callback with the same observation.
            // A callback that only fails with mass a*e/(a+w*s) has
            // normalized error w*e/(a+w*(s+e)), where a=1-w.
            auto a=one-commonWeight;
            seedError=(a*f.fails/(a+commonWeight*success(f))).toString;
            return true;
        }
        foreach(f;fixed) foreach(key,_;f.returns) if(key[0]=='@') return false;
        if(fixed.length==2)
            throw new Exception("this recursive error test has two incomparable fixed points and no least one");
        throw new Exception("this recursive error test has fixed points but no least one");
    }

    private struct RankFact { string smaller, larger; bool strict; }
    private RankFact[] rankFacts;

    private string naturalBinding(Expression e,Env env){
        e=rankArgument(e);
        if(auto number=cast(LiteralExp)e){
            auto n=number.asIntegerConstant();
            if(n && n.get()>=0) return text("#",n.get());
        }
        if(auto field=cast(FieldExp)e){
            if(field.f.name!="length" || field.f.meaning || !cast(ArrayTy)field.e.type) return null;
            auto array=cast(Identifier)rankArgument(field.e);
            if(!array || !array.meaning) return null;
            auto value=splitValue(array.meaning,env);
            return value?arrayLength(value):null;
        }
        auto id=cast(Identifier)e;
        if(!id || !id.meaning || isNumericTy(id.type)!=NumericType.ℕt) return null;
        return splitValue(id.meaning,env);
    }

    // Only inspect comparisons of constants, variables and array lengths.
    // No operand can change the values used by an earlier comparison.
    private bool comparisonFacts(Expression condition,bool positive,Env env,ref RankFact[] facts){
        condition=rankArgument(condition);
        if(auto negate=cast(UNotExp)condition) return comparisonFacts(negate.e,!positive,env,facts);
        auto test=cast(ABinaryExp)condition;
        if(!test) return false;
        bool bits=test.e1.type is Bool() && test.e2.type is Bool();
        bool conjunction=!!cast(AndThenExp)test || !!cast(AndExp)test || bits && !!cast(BitAndExp)test;
        bool disjunction=!!cast(OrElseExp)test || !!cast(OrExp)test || bits && !!cast(BitOrExp)test;
        if(conjunction || disjunction){
            RankFact[] children;
            if(!comparisonFacts(test.e1,positive,env,children) ||
               !comparisonFacts(test.e2,positive,env,children)) return false;
            if(conjunction==positive) facts~=children;
            return true;
        }
        auto left=naturalBinding(test.e1,env), right=naturalBinding(test.e2,env);
        if(!left || !right) return false;
        if(cast(EqExp)test || cast(NeqExp)test){
            if(positive==!!cast(EqExp)test) facts~=[RankFact(left,right,false),RankFact(right,left,false)];
        }else{
            bool lt=!!cast(LtExp)test, le=!!cast(LeExp)test, gt=!!cast(GtExp)test, ge=!!cast(GeExp)test;
            if(!lt && !le && !gt && !ge) return false;
            bool forward=positive==(lt || le), strict=positive==(lt || gt);
            facts~=forward?RankFact(left,right,strict):RankFact(right,left,strict);
        }
        return true;
    }

    private string withRankGuard(Expression condition,bool positive,Env env,string delegate() branch){
        RankFact[] facts;
        if(!comparisonFacts(condition,positive,env,facts) || !facts.length) return branch();
        auto saved=rankFacts;
        rankFacts~=facts;
        scope(exit) rankFacts=saved;
        return branch();
    }

    // A chain of weak comparisons proves descent exactly when some link is
    // strict. Keep the two sorts of paths distinct when there are cycles.
    private bool rankBelow(string value,string bound){
        if(!value || !rankFacts.length) return false;
        struct Path { string at; bool strict; }
        Path[] pending=[Path(value,false)];
        bool[Path] visited;
        for(size_t i=0;i<pending.length;i++){
            auto current=pending[i];
            if(current.strict && current.at==bound) return true;
            if(current in visited) continue;
            visited[current]=true;
            foreach(fact;rankFacts) if(fact.smaller==current.at)
                pending~=Path(fact.larger,current.strict||fact.strict);
        }
        return false;
    }

    private struct RankField {
        size_t index;
        string argument;
        bool array;
    }
    private struct RankPair {
        RankField major,minor;
    }
    private enum Change { unknown, same, less }
    private struct RankedCalls {
        RankField[] fields,possible;
        RankPair[] pairs;
        bool escaped;
        bool nested;
    }
    private RankedCalls[string] rankedCalls;

    private void trackRankFields(FunctionDef fd,Env env,string self){
        if(fd.ftype.cod.hasAnyFreeVar(fd.ftype.names)) return;
        RankField[] fields;
        foreach(i,p;fd.params){
            bool array=cast(ArrayTy)p.vtype !is null;
            if(array || isNumericTy(p.vtype)==NumericType.ℕt)
                fields~=RankField(i,env[p],array);
        }
        if(!fields.length) return;
        RankPair[] pairs;
        foreach(a;fields) foreach(b;fields) if(a.index!=b.index) pairs~=RankPair(a,b);
        rankedCalls[self]=RankedCalls(fields,fields,pairs);
    }

    private Expression rankArgument(Expression arg){
        while(auto let=cast(LetExp)arg){
            auto value=let.isForward(true);
            if(!value) break;
            arg=value;
        }
        return arg;
    }

    // Only successful evaluation of the original subtraction or slice
    // authorizes the call, so underflow or invalid bounds still fail first.
    private bool decreases(RankField field,Expression arg,Env env){
        arg=rankArgument(arg);
        if(!field.array && rankBelow(naturalBinding(arg,env),field.argument)) return true;
        Expression base,amount;
        if(field.array){
            auto slice=cast(SliceExp)arg;
            if(!slice) return false;
            base=slice.e;
            amount=slice.l;
        }else if(auto quotient=cast(IDivExp)arg){
            auto divisor=cast(LiteralExp)rankArgument(quotient.e2);
            if(!divisor || naturalBinding(quotient.e1,env)!=field.argument) return false;
            auto n=divisor.asIntegerConstant();
            return n && n.get()>1 && rankBelow("#0",field.argument);
        }else{
            auto diff=cast(NSubExp)arg;
            if(!diff) return false;
            base=diff.e1;
            amount=diff.e2;
        }
        base=rankArgument(base);
        amount=rankArgument(amount);
        if(!cast(Identifier)base || trivial(base,env)!=field.argument) return false;
        if(auto literal=cast(LiteralExp)amount){
            auto k=literal.asIntegerConstant();
            return k && k.get()>0;
        }
        auto value=naturalBinding(amount,env);
        return value && rankBelow("#0",value);
    }

    private string rankedCall(CallExp call,Env env){
        auto name=cast(Identifier)call.e;
        if(!name || !name.meaning) return null;
        auto fd=cast(FunctionDef)name.meaning.canonicalSource;
        if(!fd) return null;
        auto self=fd in env;
        if(!self) return null;
        auto calls=*self in rankedCalls;
        if(!calls) return null;
        auto arg=rankArgument(call.arg);
        Expression[] args;
        if(fd.isTuple){
            auto tuple=cast(TupleExp)arg;
            if(!tuple) return null;
            args=tuple.e;
        }else args=[arg];
        if(args.length!=fd.params.length) return null;
        auto change=new Change[args.length];
        foreach(field;calls.fields){
            auto e=rankArgument(args[field.index]);
            if(cast(Identifier)e && trivial(e,env)==field.argument) change[field.index]=Change.same;
            else if(decreases(field,e,env)) change[field.index]=Change.less;
        }
        RankPair[] pairs;
        foreach(pair;calls.pairs){
            auto first=change[pair.major.index];
            if(first==Change.less || first==Change.same && change[pair.minor.index]==Change.less)
                pairs~=pair;
        }
        calls.pairs=pairs;
        RankField[] possible;
        foreach(field;calls.possible) if(change[field.index]==Change.less) possible~=field;
        calls.possible=possible;
        if(!possible.length && !pairs.length) return null;
        calls.nested |= queryFrame.function_ !is fd || queryFrame.reachingQuery;
        recursive[*self]=true;
        return bindAs(call.arg,fd.ftype.dom,env,(string n)=>"("~*self~")("~n~")");
    }

    // At input x, rank(x)+1 unfoldings suffice. Store each approximation as a
    // Dirac at a function, so constructing it does not run any callback.
    // qsym's ordinary fixed point implements finite iteration on the depth.
    private string rankValue(string n,RankField field,FunctionDef fd){
        auto value=fd.isTuple && fd.params.length==1?"get("~n~",0)":argAt(n,field.index,fd.params.length);
        return field.array?arrayLength(value):value;
    }

    private string rankedKernel(string self,string kernel,string ftype,string element,string domain,RankedCalls calls,FunctionDef fd){
        auto n=fresh();
        if(calls.possible.length){
            auto rank=rankValue(n,calls.possible[0],fd);
            return "(λ("~n~":"~domain~")."~stagedCall(self,kernel,ftype,element,domain,rank~"+1",n)~")";
        }
        // Solve one row with the completed earlier rows available throughout.
        // The inner index may grow arbitrarily on calls to an earlier row.
        auto pair=calls.pairs[0];
        auto outer=fresh(),inner=fresh(),row=fresh(),argument=fresh();
        auto below=rankValue(argument,pair.major,fd)~"<"~rankValue(row,pair.major,fd);
        auto callback="(λ("~argument~":"~domain~").if "~below~" then "~outer~"("~argument~") else "~inner~"("~argument~"))";
        auto next="(λ("~self~":"~ftype~")."~kernel~")("~callback~")";
        auto rowBody="λ("~row~":"~domain~")."~stagedCall(inner,next,ftype,element,domain,rankValue(row,pair.minor,fd)~"+1",row);
        return "(λ("~n~":"~domain~")."~stagedCall(outer,rowBody,ftype,element,domain,rankValue(n,pair.major,fd)~"+1",n)~")";
    }

    // A stage is a Dirac at a callback. Unused branches of that callback
    // remain lazy, including at the seed when the result would be missing.
    private string stagedCall(string self,string kernel,string ftype,string element,string domain,string count,string input){
        auto seedArg=fresh(), result=fresh();
        auto seed="λ("~seedArg~":"~domain~")."~reject(element);
        return "bindD("~callbackStage(self,kernel,ftype,seed,count)~",λ("~result~":"~ftype~")."~
            result~"("~input~"))";
    }

    private string callbackStage(string previous,string value,string type,string seed,string count){
        auto stages=fresh(), k=fresh();
        auto extend="bindD("~stages~"("~k~" sub 1),λ("~previous~":"~type~").δ("~value~"))";
        return "(μ("~stages~":ℕ→Distribution("~type~")).λ("~k~":ℕ).if "~
            k~"=0 then δ("~seed~") else "~extend~")("~count~")";
    }
}
