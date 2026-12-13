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

        // Compare the distributions of two draws by value. Check that
        // constructing and sampling either law is total and atomless.
        struct Law {
            string name;
            Rational a,b;
        }
        Law atomless(CallExp call, bool constructor){
            if(!call) return Law.init;
            auto name=isPreludeCall(call);
            import std.ascii : toLower, isUpper;
            if(!name.length || isUpper(name[0])!=constructor) return Law.init;
            name=toLower(name[0])~name[1..$];
            Rational a,b;
            if(name=="exponential")
                return thresholdConstant(call.arg,a) && a>Rational(0) ? Law(name,a) : Law.init;
            if(name!="gauss" && name!="laplace" && name!="cauchy" && name!="uniform") return Law.init;
            auto args=cast(TupleExp)observationOperand(call.arg);
            if(!args || args.e.length!=2 || !thresholdConstant(args.e[0],a) ||
                    !thresholdConstant(args.e[1],b)) return Law.init;
            return b>(name=="uniform"?a:Rational(0)) ? Law(name,a,b) : Law.init;
        }
        Law[Declaration] laws,draws;
        Law sampled(Expression e){
            auto call=cast(CallExp)observationOperand(e);
            if(!call) return Law.init;
            if(inferenceName(call,null)!="sample") return atomless(call,false);
            auto value=observationOperand(call.arg);
            if(auto id=cast(Identifier)value)
                if(auto d=id.meaning in laws) return *d;
            return atomless(cast(CallExp)value,true);
        }
        foreach(s;body[0..$-1]){
            auto d=cast(DefineExp)unscopedStatement(s);
            auto id=d?cast(Identifier)d.e1:null;
            auto call=d?cast(CallExp)observationOperand(d.e2):null;
            if(!id || !call) return false;
            auto dest=destination(id,d.replacements);
            auto law=atomless(call,true);
            if(law.name) laws[dest]=law;
            else{
                auto draw=sampled(call);
                if(!draw.name) return false;
                draws[dest]=draw;
            }
        }
        bool ranks(Expression draw, Expression fresh){
            auto id=cast(Identifier)observationOperand(draw);
            return id && id.meaning in draws && draws[id.meaning]==sampled(fresh);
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

    // Ratios of adjacent gamma integrals give shape/rate. The same
    // identity for the Poisson mixture of a negative binomial gives
    // shape*(1-p)/p. Geometric is the shape-one case. Preserve argument
    // evaluation and the checked constructor domains, including the empty
    // law at p=0, whose normalization fails inside infer.
    private string familyMean(CallExp call,Env env){
        import ast.semantic_ : isPreludeCall;
        import astopt : deferIntegration,trace;
        if(noCheck || sourceStage || trace || deferIntegration || isPreludeCall(call)!="expectation")
            return null;
        auto law=cast(CallExp)observationOperand(call.arg);
        if(!law) return null;
        auto name=isPreludeCall(law);
        bool waiting=name=="Geometric" || name=="NegBinomial";
        if(!waiting && name!="ChiSquared" && name!="Gamma") return null;
        auto tuple=cast(TupleExp)observationOperand(law.arg);
        auto args=tuple?tuple.e:[law.arg];
        if(args.length!=(name=="Gamma" || name=="NegBinomial" ? 2 : 1)) return null;
        return bindValues(args,env,[],(values){
            string param(size_t i){ return "("~coerceValue(values[i],args[i].type,ℝ(),env)~")"; }
            string valid,mean;
            if(waiting){
                auto p=param(args.length-1);
                valid="0<"~p~"∧"~p~"≤1";
                mean="(1-"~p~")/"~p;
                if(args.length==2){
                    auto shape=param(0);
                    valid="0<"~shape~"∧"~valid;
                    mean=shape~"*("~mean~")";
                }
            }else{
                auto a=param(0);
                valid="0≤"~a;
                if(name=="ChiSquared"){
                    valid~="∧"~a~"=floor("~a~")";
                    mean=a;
                }else{
                    auto rate=param(1);
                    valid~="∧0<"~rate;
                    mean=a~"/"~rate;
                }
            }
            return "(if "~valid~" then "~point("("~mean~":ℝ)")~" else "~fault("ℝ")~")";
        });
    }

    // A Bernoulli callback has total mass one even outside [0,1].
    // There the checked sampler produces only errors. An assertion
    // transfers its false branch to the error marker, without rejection.
    private string inferredCoin(CallExp call,Env env,string op){
        import ast.semantic_ : isPreludeCall;
        import astopt : deferIntegration,trace;
        if(noCheck || sourceStage || trace || deferIntegration) return null;
        auto closure=inferredSource(op=="infer"?call:call.arg,env);
        auto fd=closure.function_;
        if(!fd || fd.params.length || !fd.body_) return null;
        auto body=fd.body_.s;
        if(!body.length || body.length>2) return null;
        auto result=cast(ReturnExp)unscopedStatement(body[$-1]);
        if(!result || !result.e) return null;
        auto test=observationOperand(result.e);
        bool assertion=body.length==2;
        if(assertion){
            auto check=cast(AssertExp)unscopedStatement(body[0]);
            auto empty=cast(TupleExp)test;
            if(!check || !empty || empty.e.length || fd.ret !is unit) return null;
            test=observationOperand(check.e);
        }else if(fd.ret !is Bool()) return null;
        auto negated=cast(UNotExp)test;
        if(negated) test=observationOperand(negated.e);
        auto draw=cast(CallExp)test;
        if(!draw || (isPreludeCall(draw)!="flip" && isPreludeCall(draw)!="bernoulli")) return null;
        // Read only total arithmetic in the original environment. A fresh
        // draw or a fallible argument must still run inside the callback.
        auto p=observedScalar(draw.arg,enterBlock(fd.body_,closure.captured)).term;
        if(!p) return null;
        auto valid="0≤"~p~"∧"~p~"≤1";
        auto yes=negated?"(1-"~p~")":p;
        auto no=negated?p:"(1-"~p~")";
        if(op=="expectation"){
            if(assertion) return null;
            return "(if "~valid~" then "~point(yes)~" else "~fault("ℝ")~")";
        }
        if(op=="errorPr")
            return point("(if "~valid~" then "~(assertion?no:"(0:ℝ)")~" else (1:ℝ))");
        auto failure=fault(assertion?"Unit":"𝔹");
        auto kernel="addD(scaleD("~no~","~(assertion?failure:point("false"))~
            "),scaleD("~yes~","~point(assertion?"()":"true")~"))";
        return point("(if "~valid~" then "~kernel~" else "~failure~")");
    }

    private string inferenceCall(CallExp call,Env env){
        if(auto mean=familyMean(call,env)) return mean;
        auto op=inferenceName(call,env);
        if(op=="infer" || op=="errorPr" || op=="expectation")
            if(auto law=inferredCoin(call,env,op)) return law;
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
