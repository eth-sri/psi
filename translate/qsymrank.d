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
            ABinaryExp diff=cast(NSubExp)arg;
            if(!diff && arg.type is ℕt()) diff=cast(SubExp)arg;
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
