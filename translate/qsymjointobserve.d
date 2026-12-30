// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymjointobserve;

import ast.declaration : Declaration, FunctionDef, VarDecl;
import ast.expression;
import ast.semantic_ : isPreludeCall;
import ast.type;
import qsymobserve : unscopedStatement, observationOperand;

// An observed projection needs more than the marginal law of the tuple.
// Keep the source chart of a known infer callback until the projection
// is consumed. The result still includes all coordinates, in order.
struct JointObservation {
    FunctionDef producer;
    DefineExp binding;
    Expression[] scored;
    Identifier parameter;
    Expression[] unpack;
}

private CallExp prelude(Expression e,string name) {
    auto c=cast(CallExp)observationOperand(e);
    if(!c || c.isSquare || c.argumentsFirst) return null;
    auto inst=cast(CallExp)c.e;
    return inst && inst.isSquare && isPreludeCall(inst)==name ? c : null;
}

private FunctionDef direct(Expression e) {
    if(auto l=cast(LambdaExp)e) return l.fd;
    if(auto id=cast(Identifier)e) if(id.meaning)
        return cast(FunctionDef)id.meaning.canonicalSource;
    return null;
}

private FunctionDef inferred(Expression e,JointSources sources=null,bool parameterOnly=false) {
    auto ty=e?cast(CallExp)e.type:null;
    if(!ty || !ty.isSquare || isPreludeCall(ty)!="Distribution") return null;
    // Only follow the declaration of this version of an identifier. The
    // checker gives a replacement or a join its own source declaration.
    bool[VarDecl] seen;
    while(auto id=cast(Identifier)observationOperand(e)) {
        if(!id.meaning) return null;
        auto key=id.meaning.canonicalSource;
        if(auto known=key in sources) return *known;
        auto d=cast(VarDecl)key;
        if(!d || !d.initializer || d in seen || !isEqual(d.initializer.type,id.type,null)) return null;
        seen[d]=true;
        e=d.initializer;
    }
    if(parameterOnly) return null;
    auto call=prelude(e,"infer");
    if(!call) return null;
    auto f=direct(observationOperand(call.arg));
    if(!f || f.params.length || f.isSquare || !f.body_ ||
       !f.ret || !f.ret.isTupleTy || !isEqual(f.ret,ty.arg,null) ||
       f.capturedDecls.length || f.body_.s.length<2) return null;
    return f;
}

// Only copy projections of values. Moving a possibly failing computation
// in the result tuple past the observation would scale its error mass.
private bool valueTree(Expression e) {
    e=observationOperand(e);
    if(cast(Identifier)e || cast(LiteralExp)e) return true;
    if(auto u=cast(UMinusExp)e) return valueTree(u.e);
    if(auto b=cast(PowExp)e)
        return isSubtype(b.e2.type,ℕt()) && valueTree(b.e1) && valueTree(b.e2);
    if(cast(AddExp)e || cast(SubExp)e || cast(MulExp)e) {
        auto b=cast(ABinaryExp)e;
        return valueTree(b.e1) && valueTree(b.e2);
    }
    if(auto t=cast(TupleExp)e) {
        foreach(field;t.e) if(!valueTree(field)) return false;
        return true;
    }
    return false;
}

alias JointSources=FunctionDef[Declaration];

JointObservation observedJoint(Expression[] seq, JointSources sources, bool parameterOnly=false) {
    if(seq.length<2) return JointObservation.init;
    auto obs=cast(CObserveExp)unscopedStatement(seq[1]);
    if(!obs) return JointObservation.init;
    // The checker may lower a nested pattern to an unscoped sequence of
    // projections. Keep its original bindings for the continuation.
    auto first=unscopedStatement(seq[0]);
    Expression[] unpack;
    if(auto b=cast(CompoundExp)first) {
        void flatten(Expression e) {
            auto part=unscopedStatement(e);
            auto block=cast(CompoundExp)part;
            if(!block || block.blscope_) unpack~=part;
            else foreach(item;block.s) flatten(item);
        }
        flatten(b);
        if(!unpack.length) return JointObservation.init;
        first=unpack[0];
        unpack=unpack[1..$];
    }
    auto def=cast(DefineExp)first;
    if(!def || def.replacements.length || def.witnesses.length) return JointObservation.init;
    auto pattern=cast(TupleExp)def.e1;
    auto draw=prelude(def.e2,"sample");
    if(!draw || !pattern) return JointObservation.init;
    auto f=inferred(draw.arg,sources,parameterOnly);
    if(!f) return JointObservation.init;
    auto code=f.body_.s;
    foreach(stmt;code[0..$-1]) {
        auto e=unscopedStatement(stmt);
        if(cast(ObserveExp)e || cast(AssertExp)e) continue;
        auto bind=cast(DefineExp)e;
        if(!bind || !cast(Identifier)bind.e1 || bind.replacements.length ||
                bind.witnesses.length) return JointObservation.init;
    }
    auto ret=cast(ReturnExp)unscopedStatement(code[$-1]);
    auto fields=ret && ret.e ? cast(TupleExp)observationOperand(ret.e) : null;
    if(!fields || !valueTree(fields)) return JointObservation.init;
    Expression[Declaration] projections;
    bool project(Expression out_, Expression value) {
        if(auto id=cast(Identifier)out_) {
            projections[id.meaning.canonicalSource]=observationOperand(value);
            return true;
        }
        if(cast(WildcardExp)out_) return true;
        auto tuple=cast(TupleExp)out_;
        auto result=cast(TupleExp)observationOperand(value);
        if(!tuple || !result || tuple.e.length!=result.e.length) return false;
        foreach(i,p;tuple.e) if(!project(p,result.e[i])) return false;
        return true;
    }
    if(!project(pattern,fields)) return JointObservation.init;
    foreach(step;unpack) {
        auto bind=cast(DefineExp)unscopedStatement(step);
        if(!bind || bind.replacements.length || bind.witnesses.length) return JointObservation.init;
        auto id=cast(Identifier)observationOperand(bind.e2);
        if(!id) return JointObservation.init;
        auto value=id.meaning.canonicalSource in projections;
        if(!value || !project(bind.e1,*value)) return JointObservation.init;
    }
    foreach(reverse;[false,true]) {
        auto axis=cast(Identifier)observationOperand(reverse?obs.val:obs.var);
        auto t=observationOperand(reverse?obs.var:obs.val);
        auto target=cast(Identifier)t;
        if(!axis || axis.type !is ℝ() || (!target && !cast(LiteralExp)t)) continue;
        if(target && target.meaning.canonicalSource in projections) continue;
        auto coordinate=axis.meaning.canonicalSource in projections;
        if(coordinate && (*coordinate).type is ℝ()) {
            auto site=new CObserveExp(*coordinate,t);
            auto scored=code[0..$-1] ~ site ~ code[$-1];
            return JointObservation(f,def,scored,target,unpack);
        }
    }
    return JointObservation.init;
}

// A polymorphic function or its returned closures may consume the
// coordinate. Only specialize at the supplying call, never by function
// name or global type, and never follow a dynamic call edge.
JointSources jointArguments(CallExp c,JointSources outer) {
    if(!c || c.isSquare || c.argumentsFirst) return null;
    auto inst=cast(CallExp)c.e;
    auto fd=direct(inst && inst.isSquare ? inst.e : c.e);
    if(inst && fd && fd.isSquare && fd.body_ && fd.body_.s.length==1) {
        auto r=cast(ReturnExp)fd.body_.s[0];
        fd=r && r.e ? direct(r.e) : null;
    }
    auto arrow=cast(FunTy)c.e.type;
    if(!fd || !arrow || !fd.body_ || fd.isSquare || !fd.params.length ||
       (!inst && fd.context)) return null;
    auto tuple=fd.isTuple?cast(TupleExp)observationOperand(c.arg):null;
    if(fd.isTuple && (!tuple || tuple.e.length!=fd.params.length)) return null;
    auto types=tuple?arrow.dom.isTupleTy:null;
    if(tuple && (!types || types.length!=tuple.e.length)) return null;
    JointSources sources;
    foreach(i,p;fd.params) {
        auto arg=tuple?tuple.e[i]:c.arg;
        auto producer=inferred(arg);
        if(!producer || !isEqual(tuple?types[i]:arrow.dom,arg.type,null)) continue;
        if(p.canonicalSource in outer) return null;
        sources[p.canonicalSource]=producer;
    }
    if(!sources.length) return null;
    bool seen(Expression e) {
        if(auto l=cast(LambdaExp)e) return l.fd && l.fd.body_ && seen(l.fd.body_);
        if(auto block=cast(CompoundExp)e)
            foreach(i;0..block.s.length) if(observedJoint(block.s[i..$],sources,true).producer) return true;
        foreach(child;e.components) if(child && seen(child)) return true;
        return false;
    }
    if(!seen(fd.body_)) return null;
    foreach(p,f;outer) sources[p]=f;
    return sources;
}
