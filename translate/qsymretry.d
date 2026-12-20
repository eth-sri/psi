// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymretry;

import ast.declaration : FunctionDef;
import ast.expression;
import ast.semantic_ : isPreludeCall, isBuiltInCall, BuiltIn, definitelyReturns;
import ast.type : ℝ;
import qsymobserve : unscopedStatement;

struct Retry {
    Expression probability;
    bool again;
    CompoundExp stop;
}

// Split only a literal flip followed by an exact tail call on the same
// arguments. There must be no other reference to the recursive function
// and no query that might replay the branch as part of its prefix.
Retry retryTrial(FunctionDef fd) {
    if(!fd.body_ || fd.isSquare || fd.context || fd.ret !is ℝ()) return Retry.init;
    auto seq=fd.body_.s;
    if(seq.length<2) return Retry.init;
    auto test=cast(IteExp)unscopedStatement(seq[0]);
    if(!test || !test.then || test.othw && test.othw.s.length) return Retry.init;
    auto trial=cast(CallExp)test.cond;
    if(!trial || (isPreludeCall(trial)!="flip" && isPreludeCall(trial)!="bernoulli")) return Retry.init;
    auto p=cast(DivExp)trial.arg;
    if(!p || !cast(LiteralExp)p.e1 || !cast(LiteralExp)p.e2) return Retry.init;
    auto n=p.e1.asIntegerConstant(), d=p.e2.asIntegerConstant();
    if(!n || !d || n.get()<=0 || n.get()>=d.get()) return Retry.init;

    Identifier backEdge(Expression[] arm) {
        if(arm.length!=1) return null;
        auto r=cast(ReturnExp)unscopedStatement(arm[0]);
        auto c=r?cast(CallExp)r.e:null;
        auto f=c?cast(Identifier)c.e:null;
        if(!f || !f.meaning || f.meaning.canonicalSource !is fd || c.isSquare || c.argumentsFirst) return null;
        auto tuple=cast(TupleExp)c.arg;
        auto args=tuple?tuple.e:[c.arg];
        if(args.length!=fd.params.length) return null;
        foreach(i,a;args){
            auto v=cast(Identifier)a;
            if(!v || !v.meaning || v.meaning.canonicalSource !is fd.params[i].canonicalSource) return null;
        }
        return f;
    }
    auto edge=backEdge(test.then.s);
    bool again=edge !is null;
    if(!again){
        if(!definitelyReturns(test.then)) return Retry.init;
        edge=backEdge(seq[1..$]);
        if(!edge) return Retry.init;
    }
    foreach(e;fd.body_.subexpressions) {
        if(auto v=cast(Identifier)e) if(v !is edge && v.meaning && v.meaning.canonicalSource is fd)
            return Retry.init;
        if(auto c=cast(CallExp)e){
            auto k=isBuiltInCall(c);
            if(k==BuiltIn.Expectation || k==BuiltIn.Marginal) return Retry.init;
        }
    }
    return Retry(p,again,again?null:test.then);
}
