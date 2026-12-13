module qsyminfer;

mixin template QInfer(){
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : isPreludeSymbol;
    import astopt : noCheck;

    // infer and errorPr are type applications in the checked AST. Resolve
    // the prelude declaration so ordinary PSI definitions keep their bodies.
    private string inferenceName(CallExp call,Env env){
        auto callee=call.e;
        if(auto inst=cast(CallExp)callee){
            if(!inst.isSquare) return null;
            callee=inst.e;
        }
        auto closure=genericClosure(callee,env);
        if(closure.function_) return isPreludeSymbol(closure.function_);
        return isPreludeSymbol(cast(Identifier)callee);
    }

    // Probability integral transform. For independent X,Y with the same
    // continuous law, Pr[Y <= X | X] is uniform, as is its complement.
    // A comparison of X with itself or a draw with an atom cannot use this.
    private bool continuousRank(FunctionDef entry){
        import ast.semantic_ : isPreludeCall;
        import qsym.number : Rational;
        auto body=entry.body_.s;
        auto ret=cast(ReturnExp)unscopedStatement(body[$-1]);
        auto mean=ret && ret.e ? cast(CallExp)observationOperand(ret.e) : null;
        if(!mean || isPreludeCall(mean)!="expectation") return false;
        auto infer=cast(CallExp)observationOperand(mean.arg);
        if(!infer || inferenceName(infer,null)!="infer") return false;
        auto callback=cast(LambdaExp)observationOperand(infer.arg);
        if(!callback || callback.fd.params.length || !callback.fd.body_ || callback.fd.body_.s.length!=1)
            return false;
        auto result=cast(ReturnExp)unscopedStatement(callback.fd.body_.s[0]);
        auto cmp=result && result.e ? cast(ABinaryExp)observationOperand(result.e) : null;
        if(!cmp || !(cast(LeExp)cmp || cast(LtExp)cmp || cast(GeExp)cmp || cast(GtExp)cmp)) return false;

        // Erase only total, atomless prelude constructors and draws from them.
        bool atomless(CallExp c){
            auto name=isPreludeCall(c);
            if(name=="Exponential"){
                auto rate=observedScalar(c.arg,null);
                return rate.constant && rate.value>Rational(0);
            }
            if(name!="Gauss" && name!="Laplace" && name!="Cauchy" && name!="Uniform") return false;
            auto args=cast(TupleExp)c.arg;
            if(!args || args.e.length!=2) return false;
            auto a=observedScalar(args.e[0],null), b=observedScalar(args.e[1],null);
            return a.constant && b.constant && b.value>(name=="Uniform"?a.value:Rational(0));
        }
        bool[Declaration] laws;
        Declaration[Declaration] draws;
        Declaration sampled(Expression e){
            auto call=cast(CallExp)observationOperand(e);
            if(!call || inferenceName(call,null)!="sample") return null;
            auto id=cast(Identifier)observationOperand(call.arg);
            return id && id.meaning in laws ? id.meaning : null;
        }
        foreach(s;body[0..$-1]){
            auto d=cast(DefineExp)unscopedStatement(s);
            auto id=d?cast(Identifier)d.e1:null;
            auto call=d?cast(CallExp)observationOperand(d.e2):null;
            if(!id || !call) return false;
            auto dest=destination(id,d.replacements);
            if(atomless(call)) laws[dest]=true;
            else if(auto law=sampled(call)) draws[dest]=law;
            else return false;
        }
        bool ranks(Expression draw, Expression fresh){
            auto id=cast(Identifier)observationOperand(draw);
            return id && id.meaning in draws && draws[id.meaning] is sampled(fresh);
        }
        return ranks(cmp.e1,cmp.e2) || ranks(cmp.e2,cmp.e1);
    }

    private string normalizeCallback(CallExp infer, Env env, bool measureError){
        auto arrow=cast(FunTy)infer.arg.type;
        if(!arrow || arrow.dom !is unit) return null;
        auto element=typeName(arrow.cod,env), kernel=kernelType(element);
        return bindValue(infer.arg,env,(string f){
            auto d=fresh(), mass=fresh();
            auto answer=measureError?point("("~errorMass(d,element)~"/"~mass~")"):
                point("scaleD(1/"~mass~","~d~")");
            if(!noCheck) answer="(if "~mass~"≠0 then "~answer~
                " else "~fault(measureError?"ℝ":kernel)~")";
            return "(λ("~d~":"~kernel~").(λ("~mass~":ℝ)."~answer~
                ")(massD("~d~")))(("~f~")(()))";
        });
    }

    private string inferenceCall(CallExp call,Env env){
        auto op=inferenceName(call,env);
        if(op=="infer") return normalizeCallback(call,env,false);
        if(op=="errorPr"){
            // The error probability of a normalized kernel is its error
            // weight divided by its total weight. Keep infer's zero test.
            if(!noCheck) if(auto i=cast(CallExp)call.arg) if(inferenceName(i,env)=="infer")
                return normalizeCallback(i,env,true);
            auto dist=cast(CallExp)call.arg.type;
            if(!dist || !dist.isSquare || isPreludeSymbol(cast(Identifier)dist.e)!="Distribution") return null;
            return bindValue(call.arg,env,(string d)=>point(noCheck?"(0:ℝ)":errorMass(d,typeName(dist.arg,env))));
        }
        return null;
    }
}
