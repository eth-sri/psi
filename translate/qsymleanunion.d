// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleanunion;

// The source embedding gets its witnesses from PSI's checked types and
// declarations. No qsym expressions or simplifier results are involved.
mixin template LeanUnions() {
    import ast.expression, ast.declaration, ast.type;
    import ast.semantic_ : isPreludeSymbol;
    import std.array : join;
    import std.conv : text;

    bool unions;

    string unionCarrier(Expression t, Id[] bound=null) {
        unions=true;
        if(auto u=cast(UnionTy)t) {
            if(isNumericTy(u.dom)!=NumericType.ℕt) throw unsupported(u);
            return "(Packed " ~ unionCarrier(u.cod,bound~u.name) ~ ")";
        }
        if(auto a=cast(ArrayTy)t) return "(Row " ~ unionCarrier(a.next,bound) ~ ")";
        if(auto v=cast(VectorTy)t) {
            if(auto fields=t.isTupleTy)
                return text("(Fields ",fields.length," ",unionCarrier(v.next,bound),")");
            return "(Row " ~ unionCarrier(v.next,bound) ~ ")";
        }
        if(auto tuple=cast(TupleTy)t) if(bound.length && tuple.types.length) {
            string[] components;
            foreach(field;tuple.types) components~=unionCarrier(field,bound);
            size_t i=components.length-1;
            while(i && components[i-1]==components[i]) --i;
            auto name=text("(Fields ",components.length-i," ",components[i],")");
            foreach_reverse(u;components[0..i]) name=paren(u ~ " × " ~ name);
            return name;
        }
        return carrier(t);
    }

    // PSI compares union members using the usual comparison of the payload.
    // A product is ordered by the first unequal field, then by its length.
    string productComparison(ABinaryExp b,string x,string y) {
        unions=true;
        struct Part {
            Expression type;
            string term;
            bool indexed; // a previous lookup can be undefined at an open index
        }
        Part member(Part a) {
            while(auto u=cast(UnionTy)a.type) {
                auto open=a.indexed ? "readMember " : "Option.map unpackMember ";
                a=Part(u.cod,open ~ paren(a.term),a.indexed);
            }
            a.type=shape(a.type);
            return a;
        }
        string compare(Part a,Part b,bool less,bool inLoop=false) {
            visit();
            a=member(a);
            b=member(b);
            if(isNumericTy(a.type) && isNumericTy(b.type)) {
                if(!less && a.type is Bool() && b.type is Bool())
                    return "Functions.eqB.apply " ~ paren(a.term) ~ " " ~ paren(b.term);
                auto t=isNumericTy(a.type)>isNumericTy(b.type)?a.type:b.type;
                if(t is Bool()) t=ℕt();
                if(!less && t is ℕt()) t=ℤt();
                if(isNumericTy(t)>NumericType.ℝ) throw unsupported(t);
                auto suffix=["","","N","Z","Q","R"][isNumericTy(t)];
                auto f=less ? (t is ℝ()?"Value.lt":"Functions.lt" ~ suffix ~ ".apply") : "eq" ~ suffix;
                return f ~ " " ~ paren(castValue(a.term,a.type,t)) ~ " " ~ paren(castValue(b.term,b.type,t));
            }
            ITupleTy fields(Part p) {
                if(auto v=cast(VectorTy)p.type) if(!inLoop && isNumericTy(v.next)) return null;
                return p.type.isTupleTy;
            }
            auto left=fields(a), right=fields(b);
            string length(Part p,bool integer) {
                if(auto t=p.type.isTupleTy)
                    return text("some (",t.length,integer?" : ℤ)":" : ℕ)");
                auto n="rowLength " ~ paren(p.term);
                return integer?"toInt " ~ paren(n):n;
            }
            Part field(Part p,string index,size_t k) {
                if(auto t=fields(p)) return Part(t[k],projection(t,p.term,k,p.indexed),p.indexed);
                if(auto t=cast(VectorTy)p.type) if(t.isTupleTy)
                    return Part(t.next,"Tensor.getValue " ~ paren(p.term) ~ " " ~ paren(index),true);
                auto item=rowElement(p.type);
                if(!item) throw unsupported(p.type);
                auto access=p.indexed ? "readEntry " : "lookupRow ";
                return Part(item,access ~ paren(p.term) ~ " " ~ paren(index),true);
            }
            string step(string index,size_t k,string tail) {
                auto l=field(a,index,k), r=field(b,index,k);
                auto loop=inLoop || (!left && !right);
                auto same=compare(l,r,false,loop);
                string arg(string term) { return "\n  " ~ indent(paren(term)); }
                if(!less) return "Value.and" ~ arg(same) ~ arg(tail);
                return "RowChoice.select" ~ arg(same) ~ arg(tail) ~ arg(compare(l,r,true,loop));
            }
            auto end=(less?"Functions.ltN.apply ":"eqZ ") ~ paren(length(a,!less)) ~ " " ~ paren(length(b,!less));
            bool emptyItem(Part p) {
                if(auto v=cast(VectorTy)p.type) return isEmpty(v.next);
                return isEmpty(rowElement(p.type));
            }
            if(emptyItem(a) || emptyItem(b)) return end;
            if(left || right) {
                import std.algorithm : min;
                auto n=left?left.length:right.length;
                if(left && right) n=min(n,right.length);
                auto tail=end;
                foreach_reverse(k;0..n) {
                    auto index=text("some (",k," : ℕ)");
                    auto next=step(index,k,tail);
                    if(left && right) tail=next;
                    else {
                        auto available="Functions.ltN.apply " ~ paren(index) ~ " " ~ paren(length(left?b:a,false));
                        tail="RowChoice.select " ~ paren(available) ~ " " ~ paren(next) ~ " " ~ paren(end);
                    }
                }
                return tail;
            }
            auto i=fresh(), rest=fresh();
            return "comparePrefix " ~ paren(length(a,false)) ~ " " ~ paren(length(b,false)) ~ " " ~
                paren(end) ~ " fun " ~ i ~ " " ~ rest ~ " =>\n  " ~ indent(step(i,0,rest));
        }
        Expression storage(Expression e) {
            auto id=cast(Identifier)withoutIdentityAnnotations(e);
            return id?shape(e.type,id.meaning):e.type;
        }
        auto l=Part(storage(b.e1),x), r=Part(storage(b.e2),y);
        bool less=!cast(EqExp)b && !cast(NeqExp)b;
        auto result=cast(GtExp)b || cast(LeExp)b ? compare(r,l,less) : compare(l,r,less);
        return cast(NeqExp)b || cast(LeExp)b || cast(GeExp)b ? "Value.not " ~ paren(result) : result;
    }

    string witnessValue(Expression e, Locals env) {
        if(auto n=e.asIntegerConstant()) return text("some (",n.get()," : ℕ)");
        if(auto v=atomic(e,env)) return v;
        // A dependent length may refer directly to an evaluated row.
        if(auto f=cast(FieldExp)e) if(f.f.name=="length" && !f.f.meaning)
            if(auto v=value(f,env)) return v;
        if(auto b=cast(ABinaryExp)e) {
            auto op=cast(AddExp)b?"addN":cast(MulExp)b?"mulN":cast(PowExp)b?"Functions.powNN.apply":
                cast(IDivExp)b && isSubtype(b.e1.type,ℕt()) && isSubtype(b.e2.type,ℕt())?"Functions.divN.apply":null;
            if(op) return op ~ " " ~ paren(witnessValue(b.e1,env)) ~ " " ~ paren(witnessValue(b.e2,env));
        }
        throw unsupported(e);
    }

    string openLocals(string name, VarDecl[] witnesses, Expression[] opened, ref Locals env) {
        foreach(i,w;witnesses) {
            unions=true;
            env[w]=name ~ ".1";
            if(cast(UnionTy)opened[i]) name=paren("unpackMember " ~ name);
        }
        return name;
    }

    string openValue(OpenExp o, Locals env, Expression answer, Then next) {
        unions=true;
        return read(o.e,env,answer,(string v) {
            foreach(i,w;o.witnesses) if(cast(UnionTy)o.opened[i])
                v="Option.map unpackMember " ~ paren(v);
            return next(v);
        });
    }

    // A square natural parameter represents the length inferred by PSI.
    // Open the actual argument first when that length reads its witness.
    string indexedApplication(CallExp c, Locals env, Expression answer) {
        auto inst=cast(CallExp)c.e;
        if(!inst || !inst.isSquare || c.isSquare) return null;
        auto id=cast(Identifier)inst.e;
        auto outer=id && id.meaning?cast(FunctionDef)id.meaning.canonicalSource:null;
        if(!outer || !outer.isSquare || outer.params.length!=1 || outer.params[0].vtype !is ℕt() ||
           !outer.body_ || outer.body_.s.length!=1 || outer.capturedDecls.length || outer.context) return null;
        auto ret=cast(ReturnExp)outer.body_.s[0];
        auto lambda=ret?cast(LambdaExp)ret.e:null;
        auto fd=lambda?lambda.fd:null;
        if(!fd || !fd.body_ || fd.isTuple || fd.params.length!=1 || !cast(VectorTy)fd.params[0].vtype)
            return null;
        auto input=c.arg;
        while(auto l=cast(LetExp)input) {
            auto arg=l.isForward(true);
            if(!arg) break;
            input=arg;
        }
        auto v=cast(VectorTy)input.type;
        if(!v) return null;
        bool dynamic;
        foreach(x;v.num.freeIdentifiers) if(x.meaning && isUnionWitness(x.meaning)) dynamic=true;
        if(!dynamic) return null;
        unions=true;
        auto name=local(outer.getName,"call");
        if(outer !in functions) {
            functions[outer]=name;
            auto n=outer.params[0], x=fd.params[0];
            Locals inner;
            inner[n]=local(n.getName);
            inner[x]=local(x.getName);
            auto previous=current;
            current=fd;
            scope(exit) current=previous;
            auto body=statements(fd.body_.s,inner,fd.ret,(Locals _){
                if(fd.ret is unit) return point("some ()");
                throw unsupported(fd);
            });
            helpers~=name ~ " ("
                ~ inner[n] ~ " : ℕ) (" ~ inner[x] ~ " : " ~ unionCarrier(x.vtype,[n.getId]) ~ ") : "
                ~ (checked?"Checked ":"Program ") ~ carrier(fd.ret) ~ " :=\n  " ~ indent(body) ~ "\n\n";
        }
        string apply(string row,Locals scope_) {
            return read(inst.arg,scope_,answer,(size)=>"assign " ~ paren(size) ~ " fun index =>\n"
                ~ "assign " ~ paren(row) ~ " (" ~ name ~ " index)");
        }
        if(auto opening=cast(OpenExp)input) {
            auto variable=fresh();
            auto inner=env.dup;
            auto row=openLocals(variable,opening.witnesses,opening.opened,inner);
            return read(opening.e,env,answer,(value)=>"assign " ~ paren(value) ~ " fun " ~ variable
                ~ " =>\n" ~ apply("some " ~ row,inner));
        }
        return read(input,env,answer,(value)=>apply(value,env));
    }

    string packedArgument(Expression e, UnionTy target, Locals env, Expression answer, Then next) {
        return packValue(e.type,target,env,statedType(e),
            (payload,bound,k)=>memberArgument(e,payload,bound,env,answer,k),next);
    }

    // The same witnesses are required at an implicit weakening (e.g.
    // loop entry) as at an explicit argument or return boundary.
    string packValue(Expression from, UnionTy target, Locals env, Expression stated,
                     string delegate(Expression,Id[],Then) produce, Then next) {
        unions=true;
        Expression member=target;
        string[] indices;
        Id[] bound;
        Expression payload=target;
        while(auto u=cast(UnionTy)member) {
            auto ty=cast(UnionTy)payload;
            if(!ty || isNumericTy(u.dom)!=NumericType.ℕt) throw unsupported(u);
            UnionTy relabeled;
            auto w=unionWitness(from,u,relabeled,null,stated);
            if(!w) throw unsupported(from);
            indices~=witnessValue(w,env);
            member=relabeled.cod.substitute(relabeled.name,w);
            bound~=ty.name;
            payload=ty.cod;
        }
        return produce(payload,bound,(string v) {
            foreach_reverse(w;indices) v="packMember " ~ paren(w) ~ " " ~ paren(v);
            return next(v);
        });
    }

    string rowConstructor(Expression e,Expression element,Locals env,Expression answer,Then next) {
        auto row=cast(CallExp)e;
        if(!row) return null;
        auto f=row.e;
        if(auto inst=cast(CallExp)f) if(inst.isSquare) f=inst.e;
        if(isPreludeSymbol(cast(Identifier)f)!="vector") return null;
        auto args=cast(TupleExp)row.arg;
        if(!args || args.e.length!=2) throw unsupported(e);
        unions=true;
        return read(args.e[0],env,answer,(n)=>read(args.e[1],env,answer,(item)=>
            next("repeatRow " ~ paren(castValue(n,args.e[0].type,ℕt())) ~ " " ~
                 paren(castValue(item,args.e[1].type,element)))));
    }

    // Array types and vectors of hidden length use the same finite lookup.
    string rowValue(Expression e,Expression element,Locals env,Expression answer,Then next) {
        if(auto row=rowConstructor(e,element,env,answer,next)) return row;
        if(auto literal=cast(VectorExp)e) {
            unions=true;
            string collect(size_t i,string[] items) {
                if(i==literal.e.length) return next("rowLiteral [" ~ items.join(", ") ~ "]");
                auto x=literal.e[i];
                return argument(x,element,env,answer,(item)=>collect(i+1,items~item));
            }
            return collect(0,null);
        }
        return null;
    }

    string materialize(string computation, Expression result) {
        auto fields=result.isTupleTy;
        auto row=fresh();
        string[] entries;
        foreach(i;0..fields.length) {
            visit();
            entries~=text("rowEntry ",row," ",i);
        }
        return sequence(computation,row,point(product(fields,entries)),result);
    }

    string memberArgument(Expression e,Expression payload,Id[] bound,Locals env,Expression answer,Then next) {
        if(auto l=cast(LetExp)e) if(auto src=l.isForward(true))
            return memberArgument(src,payload,bound,env,answer,next);
        if(auto v=cast(VectorTy)payload) if(v.num.hasAnyFreeVar(bound)) {
            if(auto row=rowValue(e,v.next,env,answer,next)) return row;
            return read(e,env,answer,next);
        }
        if(auto tuple=cast(TupleExp)e) if(auto fields=payload.isTupleTy) {
            if(fields.length!=tuple.e.length) throw unsupported(e);
            string collect(size_t i,string[] items) {
                if(i==fields.length) return next(product(fields,items));
                return memberArgument(tuple.e[i],fields[i],bound,env,answer,(item)=>collect(i+1,items~item));
            }
            return collect(0,null);
        }
        return argument(e,payload,env,answer,next);
    }
}
