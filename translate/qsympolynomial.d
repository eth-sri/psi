module qsympolynomial;

import std.conv : text;
import util : ℤ;

// A syntax tree avoids expanding powers in the source polynomial. All terms
// in this fragment are total on ℝ, including the constant zero polynomial.
enum POp { constant, variable, add, mul, power, scale }
class Poly {
    POp op;
    ℤ n;
    Poly a, b;
    string factor;
    this(POp op, ℤ n, Poly a=null, Poly b=null) {
        this.op=op; this.n=n; this.a=a; this.b=b;
    }
    static Poly num(ℤ n) { return new Poly(POp.constant,n); }
    Poly add(Poly v) { return new Poly(POp.add,ℤ(0),this,v); }
    Poly mul(Poly v) { return new Poly(POp.mul,ℤ(0),this,v); }
    Poly pow(ℤ exponent) { return new Poly(POp.power,exponent,this); }
    Poly scale(string factor) {
        auto scaled=new Poly(POp.scale,ℤ(0),this);
        scaled.factor=factor;
        return scaled;
    }
    Poly derivative() {
        final switch(op) {
        case POp.constant: return num(ℤ(0));
        case POp.variable: return num(ℤ(1));
        case POp.add: return a.derivative.add(b.derivative);
        case POp.mul: return a.derivative.mul(b).add(a.mul(b.derivative));
        case POp.scale: return a.derivative.scale(factor);
        case POp.power: return n==0?num(ℤ(0)):num(n).mul(a.pow(n-1)).mul(a.derivative);
        }
    }
    string at(string value) {
        final switch(op) {
        case POp.constant: return text("(",n,":ℝ)");
        case POp.variable: return value;
        case POp.add: return "("~a.at(value)~"+"~b.at(value)~")";
        case POp.mul: return "("~a.at(value)~"*"~b.at(value)~")";
        case POp.power: return text("(",a.at(value),"^",n,")");
        case POp.scale: return "("~factor~"*"~a.at(value)~")";
        }
    }
}

mixin template QPolynomials() {
    import qsympolynomial : Poly, POp;
    import util : ℤ;
    import ast.declaration, ast.expression, ast.type;
    import ast.semantic_ : isBuiltInCall, isPreludeCall, isPreludeSymbol, BuiltIn;
    import qsymsample : parseSampleLiteral;

    private Expression polyReturned(FunctionDef fd) {
        if (!fd || !fd.body_ || fd.body_.s.length!=1) return null;
        auto ret=cast(ReturnExp)fd.body_.s[0];
        return ret?rankArgument(ret.e):null;
    }
    private static bool polyParam(Expression e, Declaration p) {
        auto id=cast(Identifier)e;
        for (auto d=id?id.meaning:null; d; d=d.splitFrom)
            if (d is p || d.canonicalSource is p) return true;
        return false;
    }

    // Recognize the checked or unchecked sym projection of a real-valued
    // kernel's first moment. The aliases belong to the literal signature.
    private bool momentDerivative(Expression e, Declaration f, Declaration x) {
        e=rankArgument(e);
        if(auto ann=cast(TypeAnnotationExp)e)
            return ann.type is ℝ() && momentDerivative(ann.e,f,x);
        auto call=cast(CallExp)e;
        if(!call || call.type !is ℝ() || isBuiltInCall(call)!=BuiltIn.sampleFrom) return false;
        auto t=cast(TupleExp)call.arg;
        if(!t || t.e.length!=3 || !polyParam(t.e[1],f) || !polyParam(t.e[2],x)) return false;
        auto literal=t.e[0].asStringConstant();
        if(!literal) return false;
        auto spec=parseSampleLiteral(literal.get());
        if(spec.results.length!=1 || spec.parameters.length!=2) return false;
        auto name=spec.parameters[0], arg=spec.parameters[1], outName=spec.results[0];
        if (name=="y" || arg=="y") return false;
        auto body=spec.body;
        auto prefix="δ(d/d"~arg~"[(∫dy "~name~"("~arg~")[y]·";
        auto suffix=")]("~arg~"))["~outName~"]";
        return body==prefix~"y"~suffix || body==prefix~"(case(y){ val(y') ⇒ y'; ⊥ ⇒ 0 })"~suffix;
    }

    private bool derivativeFactory(Expression e, Env env) {
        auto outer=sourceClosure(e,env).function_;
        if(!outer || outer.isSquare || outer.isTuple || outer.params.length!=1) return false;
        auto callback=cast(FunTy)outer.params[0].vtype;
        if(!callback || callback.dom !is ℝ() || callback.cod !is ℝ()) return false;
        auto lam=cast(LambdaExp)polyReturned(outer);
        if(!lam) return false;
        auto fd=lam.fd;
        if(fd.isTuple || fd.params.length!=1 || fd.params[0].vtype !is ℝ() || fd.ret !is ℝ()) return false;
        auto body=polyReturned(fd);
        if(auto cond=cast(IteExp)body) {
            // Only a constant choice may be removed. Moving through a sampled
            // guard could otherwise elide its failure, rejection, or divergence.
            auto guard=rankArgument(cond.cond);
            if(auto id=cast(Identifier)guard)
                if(isPreludeSymbol(id)=="__NOCHECK__") guard=id.getInitializer();
            if(!cast(LiteralExp)guard) return false;
            auto branch=isTrue(guard)?cond.then:isFalse(guard)?cond.othw:null;
            if(!branch || branch.s.length!=1) return false;
            body=branch.s[0];
        }
        return momentDerivative(body,outer.params[0],fd.params[0]);
    }

    private Poly polynomialBody(Expression e, Declaration x) {
        if(!e) return null;
        e=rankArgument(e);
        if(auto a=cast(TypeAnnotationExp)e)
            return isSubtype(a.e.type,a.type) && isSubtype(a.type,ℝ())?polynomialBody(a.e,x):null;
        if(polyParam(e,x)) return new Poly(POp.variable,ℤ(0));
        if(auto literal=cast(LiteralExp)e) {
            auto v=literal.asIntegerConstant();
            return v?Poly.num(v.get()):null;
        }
        if(auto n=cast(UMinusExp)e) {
            auto value=polynomialBody(n.e,x);
            return value?Poly.num(ℤ(-1)).mul(value):null;
        }
        auto b=cast(ABinaryExp)e;
        if(!b || !isSubtype(e.type,ℝ())) return null;
        auto left=polynomialBody(b.e1,x), right=polynomialBody(b.e2,x);
        if(!left || !right) return null;
        if(cast(AddExp)b) return left.add(right);
        if(cast(SubExp)b) return left.add(Poly.num(ℤ(-1)).mul(right));
        if(cast(MulExp)b) return left.mul(right);
        if(cast(PowExp)b && right.op==POp.constant && right.n>=0 && isSubtype(b.e2.type,ℕt()))
            return left.pow(right.n);
        return null;
    }

    // Only a choice at the root of the remaining outcome is distributed
    // here. In particular a power of a random value cannot be computed by
    // taking the same power of its mean.
    private Poly momentPolynomial(Expression e, Declaration x) {
        if(!e) return null;
        e=rankArgument(e);
        auto branch=cast(IteExp)e;
        if(!branch) return polynomialBody(e,x);
        auto coin=cast(CallExp)rankArgument(branch.cond);
        if(!coin || isPreludeCall(coin)!="flip" || !branch.then || !branch.othw ||
           branch.then.s.length!=1 || branch.othw.s.length!=1) return null;
        bool literal(Expression term) {
            if(auto ann=cast(TypeAnnotationExp)term)
                return isSubtype(ann.e.type,ann.type) && literal(ann.e);
            return !!cast(LiteralExp)term;
        }
        auto chance=coin.arg;
        if(!literal(chance)) {
            auto ratio=cast(DivExp)chance;
            if(!ratio || !literal(ratio.e1) || !literal(ratio.e2)) return null;
        }
        auto weights=coinWeights(chance);
        if(!weights.yes.length) return null;
        auto a=momentPolynomial(branch.then.s[0],x), b=momentPolynomial(branch.othw.s[0],x);
        return a && b?b.scale(weights.no).add(a.scale(weights.yes)):null;
    }

    private Poly polynomialCallback(Expression e, Env env) {
        e=rankArgument(e);
        if(auto c=cast(CallExp)e) if(!c.isSquare && derivativeFactory(c.e,env)) {
            auto p=polynomialCallback(c.arg,env);
            return p?p.derivative:null;
        }
        auto fd=sourceClosure(e,env).function_;
        if(!fd || fd.isSquare || fd.isTuple || fd.params.length!=1 || fd.params[0].vtype !is ℝ() || fd.ret !is ℝ())
            return null;
        return momentPolynomial(polyReturned(fd),fd.params[0]);
    }

    string polynomialDerivative(CallExp call, Env env) {
        if(call.isSquare || !cast(FunTy)call.type || !derivativeFactory(call.e,env)) return null;
        auto p=polynomialCallback(call.arg,env);
        if(!p) throw new Exception(text("sym moment derivative needs a certified smooth callback at ",call.loc));
        auto arg=fresh();
        return point("(λ("~arg~":ℝ)."~point(p.derivative.at(arg))~")");
    }
}
