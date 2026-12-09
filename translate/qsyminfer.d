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
