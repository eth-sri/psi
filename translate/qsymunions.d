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

    // A dependent union is compared as its member.  Keep the type and the
    // bound dimensions alongside each projection so this works inside
    // tuples, arrays and further unions as well as at an operand root.
    private struct Operand {
        Expression type;
        string value;
        Id[] hidden;
    }

    private string compareProduct(Operand left, Operand right, bool less, Env env, bool inLoop=false) {
        struct Span {
            ITupleTy fields;
            Expression item;
            string length;
            bool row;
        }
        Span span(Operand a) {
            if (auto t=cast(ArrayTy)a.type)
                return Span(null,t.next,arrayLength(a.value),true);
            if (auto t=cast(VectorTy)a.type) {
                if (openedVector(t) || t.num.hasAnyFreeVar(a.hidden))
                    return Span(null,t.next,arrayLength(a.value),true);
                // Use fixed projections to avoid nesting recursive scans if
                // a dimension of a composite product is known statically.
                auto known=tupleFields(a.type,env);
                if (!known || (!inLoop && isNumericTy(t.next)))
                    return Span(null,t.next,known?text(known.length):dimension(t.num,env),false);
            }
            auto fields=tupleFields(a.type,env);
            enforce(fields !is null,text("unsupported comparison operand ",a.type));
            return Span(fields,null,text(fields.length),false);
        }
        void open(ref Operand a) {
            while (auto u=cast(UnionTy)a.type) {
                a.hidden~=u.name;
                a.type=u.cod;
                a.value="get("~a.value~",1)";
            }
        }
        open(left);
        open(right);
        if (isNumericTy(left.type) && isNumericTy(right.type)) {
            if (!less && left.type is Bool() && right.type is Bool())
                return "eqB("~left.value~","~right.value~")";
            string number(Operand a) {
                return a.type is Bool() ? coerceValue(a.value,a.type,ℕt(),env) : a.value;
            }
            return "("~number(left)~(less?"<":"=")~number(right)~")";
        }
        auto x=span(left), y=span(right);
        string step(string index, size_t k, string tail) {
            Operand at(Operand a, Span s) {
                auto v=s.row ? arrayEntry(a.value,index) : "get("~a.value~","~index~")";
                auto field=s.fields?s.fields[k]:s.item;
                return Operand(s.row?field:fieldStorage(field,env),v,a.hidden);
            }
            auto l=at(left,x), r=at(right,y);
            auto loop=inLoop || (!x.fields && !y.fields);
            auto same=compareProduct(l,r,false,env,loop);
            if (!less) return "("~same~"∧"~tail~")";
            return "(if "~same~" then "~tail~" else "~compareProduct(l,r,true,env,loop)~")";
        }
        // Compare only the common prefix.  On exhaustion the shorter
        // sequence sorts first, even for differently sized empty products.
        auto end="("~x.length~(less?"<":"=")~y.length~")";
        if (isEmpty(x.item) || isEmpty(y.item)) return end;
        if (x.fields || y.fields) {
            import std.algorithm : min;
            auto n=x.fields?x.fields.length:y.fields.length;
            if (x.fields && y.fields) n=min(n,y.fields.length);
            auto tail=end;
            foreach_reverse (k;0..n) {
                auto next=step(text(k),k,tail);
                if (x.fields && y.fields) tail=next;
                else tail=text("(if ",k,"<",x.fields?y.length:x.length," then ",next," else ",end,")");
            }
            return tail;
        }
        // Recurse on the remaining left length. Unlike an ascending
        // unbounded index, this argument has a direct finite bound.
        auto loop=fresh(), i=fresh();
        auto index="("~x.length~" sub "~i~")";
        auto next=step(index,0,loop~"("~i~" sub 1)");
        return "((μ("~loop~":ℕ→𝔹).λ("~i~":ℕ).(if 0<"~i~"∧"~index~"<"~y.length~
            " then "~next~" else "~end~"))("~x.length~"))";
    }

    private string structuralComparison(ABinaryExp b, Env env) {
        if (!cast(UnionTy)b.e1.type && !cast(UnionTy)b.e2.type && !cast(ArrayTy)b.e1.type &&
            !cast(VectorTy)b.e1.type && !cast(TupleTy)b.e1.type) return null;
        bool less=cast(LtExp)b || cast(GtExp)b || cast(LeExp)b || cast(GeExp)b;
        if (!less && !cast(EqExp)b && !cast(NeqExp)b) return null;

        // Evaluate each operand once, in source order, even when the first
        // differing element or length already determines the answer.
        string operand(Expression e, Env scope_, string delegate(Operand,Env) use) {
            if (auto v=cast(VectorTy)e.type) {
                // A slice can be compared at a runtime width. Evaluate the
                // same checked bounds as when passing it to an array consumer.
                if (cast(SliceExp)e && runtimeRow(v, scope_)) {
                    auto row=arrayTy(v.next);
                    return bindAs(e,row,scope_,value => use(Operand(row,value),scope_));
                }
                if (auto result=sizedVector(e,scope_,(string row,Env after) =>
                    use(Operand(arrayTy(v.next),row),after))) return result;
            }
            return bindValue(e,scope_,v => use(Operand(e.type,v),scope_));
        }
        return operand(b.e1,env,(l,after) => operand(b.e2,after,(r,last) {
            auto result=cast(GtExp)b || cast(LeExp)b
                ? compareProduct(r,l,less,last) : compareProduct(l,r,less,last);
            return point(cast(NeqExp)b || cast(LeExp)b || cast(GeExp)b ? "not("~result~")" : result);
        }));
    }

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
