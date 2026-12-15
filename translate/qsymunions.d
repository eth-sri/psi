// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymunions;

import ast.expression, ast.declaration, ast.type;
import std.conv : text;
import std.exception : enforce;

// A union packages the witness and the member. Only a vector dimension
// mentioning a hidden witness loses its static size. Use the same carrier as
// a PSI array for that vector, also inside tuples and fixed outer vectors.
bool openedVector(Expression t) {
    auto v=cast(VectorTy)t;
    if(!v) return false;
    foreach(id;v.num.freeIdentifiers) if(id.meaning && isUnionWitness(id.meaning)) return true;
    // The checker may view a classical parameter x : T[] as T^x.length.
    // Its representation stays the original length and lookup pair.
    foreach(e;v.num.subexpressions) if(auto f=cast(FieldExp)e)
        if(!f.f.meaning && f.f.name=="length" && cast(ArrayTy)f.e.type) return true;
    return false;
}

Expression unionStorage(Expression t, Id[] hidden=[]) {
    if(auto u=cast(UnionTy)t) {
        enforce(isNumericTy(u.dom)==NumericType.ℕt, text("unsupported PSI union domain ",u.dom));
        return tupleTy([u.dom,unionStorage(u.cod,hidden~u.name)]);
    }
    if(auto v=cast(VectorTy)t) {
        auto item=unionStorage(v.next,hidden);
        if(v.num.hasAnyFreeVar(hidden) || openedVector(v)) return arrayTy(item);
        return vectorTy(item,v.num);
    }
    if(auto a=cast(ArrayTy)t) return arrayTy(unionStorage(a.next,hidden));
    if(auto p=cast(TupleTy)t) {
        Expression[] fields;
        foreach(field;p.types) fields~=unionStorage(field,hidden);
        return tupleTy(fields);
    }
    enforce(!t.hasAnyFreeVar(hidden),text("unsupported dependency in union payload ",t));
    return t;
}

mixin template QUnions() {
    import qsymunions : openedVector, unionStorage;
    import ast.expression, ast.declaration, ast.type;
    import std.exception : enforce;
    import std.conv : text;

    // Let the checker determine the witnesses. Recovering them from the
    // runtime lengths would lose information, e.g. for a product n*m.
    private string packUnion(Expression from, UnionTy target, Env env,
                             string delegate(Expression,string delegate(string)) produce,
                             string delegate(string) use, Expression stated=null) {
        Expression member=target;
        Expression storage=unionStorage(target);
        Expression[] indices;
        while(auto u=cast(UnionTy)member) {
            UnionTy relabeled;
            auto w=unionWitness(from,u,relabeled,null,stated);
            enforce(w !is null,text("missing witness for ",from," in ",u));
            indices~=w;
            member=relabeled.cod.substitute(relabeled.name,w);
            storage=storage.isTupleTy[1];
        }
        return produce(storage,(string payload) {
            foreach_reverse(w;indices) payload="(("~dimension(w,env)~":ℕ),"~payload~")";
            return use(payload);
        });
    }

    private string unionConversion(string value, Expression from, Expression to, Env env) {
        if(auto u=cast(UnionTy)from) {
            auto storage=unionStorage(u);
            auto payload="get("~value~",1)";
            if(auto target=cast(UnionTy)to) {
                auto name=u.freshName(target);
                if(isSubtype(u.relabel(name).cod,target.relabel(name).cod)) {
                    auto converted=coerceValue(payload,storage.isTupleTy[1],unionStorage(target).isTupleTy[1],env);
                    return "(get("~value~",0),"~converted~")";
                }
            }
            return coerceValue(payload,storage.isTupleTy[1],to,env);
        }
        return packUnion(from,cast(UnionTy)to,env,
            (storage,emit)=>emit(coerceValue(value,from,storage,env)),(v)=>v);
    }

    // A definition opens the already evaluated value once. The witness
    // declarations and all uses of the payload refer to that same value.
    private string openPackage(string v, VarDecl[] witnesses, Expression[] opened, Env env) {
        foreach(i,w;witnesses) {
            env[w]="get("~v~",0)";
            if(cast(UnionTy)opened[i]) v="get("~v~",1)";
        }
        return v;
    }

    // An inferred dimension can read an opening introduced by the actual
    // argument. Evaluate that argument before the implicit type application
    // and share its value with the ordinary call translation.
    private string openedApplication(CallExp c, Env env) {
        auto tuple=cast(TupleExp)c.arg;
        auto args=tuple?tuple.e:[c.arg];
        string collect(size_t i, string[] values) {
            if(i<args.length)
                return bindValue(args[i],env,(v)=>collect(i+1,values~v));
            methodOperands[c.arg]=tuple?tupleValue(values):values[0];
            scope(exit) methodOperands.remove(c.arg);
            return expr(c,env);
        }
        return collect(0,null);
    }

    private string bindOpening(OpenExp e, Env env, string delegate(string) k) {
        return bindValue(e.e,env,(string v) {
            string[] prior;
            foreach(w;e.witnesses) prior~=env.get(w,null);
            scope(exit) foreach(i,w;e.witnesses) {
                if(prior[i]) env[w]=prior[i];
                else env.remove(w);
            }
            if(e.scalar) env[e.witnesses[0]]=v;
            else v=openPackage(v,e.witnesses,e.opened,env);
            return k(v);
        });
    }
}
