module qsymrecursive;

// A node in a positive recursive family is observed by following a finite path.
// One function per nominal node kind returns its nonrecursive fields and the
// lengths of recursive child arrays. Its domain contains exactly the paths to
// that kind. Children can therefore be recovered, also for empty arrays.
mixin template QRecursiveRecords(){
    import ast.declaration, ast.expression, ast.type;
    import std.algorithm : canFind, sort;
    import std.conv : text;
    import std.exception : enforce;

    private AggregateTy[][DatDecl] pathFamilies;

    private AggregateTy pathChild(VarDecl field){
        auto ty=field.vtype;
        if(auto arr=cast(ArrayTy)ty) ty=arr.next;
        return recordOf(ty);
    }

    private AggregateTy[] pathFamily(AggregateTy root){
        if(auto known=root.decl in pathFamilies) return *known;
        AggregateTy[] reachable;
        void visit(AggregateTy node){
            if(reachable.canFind(node)) return;
            reachable~=node;
            foreach(field;recordFields(node)) if(auto child=pathChild(field)) visit(child);
        }
        visit(root);
        bool returns(AggregateTy node,AggregateTy[] seen){
            if(seen.canFind(node)) return false;
            foreach(field;recordFields(node)) if(auto child=pathChild(field))
                if(child is root || returns(child,seen~node)) return true;
            return false;
        }
        AggregateTy[] family;
        foreach(node;reachable) if(returns(node,null)) family~=node;
        // Mutually recursive nominal declarations must agree on functions'
        // positions, independently of the declaration first queried.
        family.sort!((a,b)=>a.decl.getName<b.decl.getName);
        foreach(i,node;family){
            enforce(!i || node.decl.getName!=family[i-1].decl.getName,"recursive record names must be distinct within their family");
            enforce(!node.decl.hasParams && !recordCaptures(node).length,
                "recursive record families with type parameters or captured declarations require an indexed path label");
            pathFamilies[node.decl]=family;
        }
        return pathFamilies[root.decl]=family;
    }

    private bool isPathEdge(VarDecl field,AggregateTy[] family){
        auto child=pathChild(field);
        return child && family.canFind(child);
    }

    private bool[DatDecl] heightWitnesses;

    private bool smallerReceiver(Expression child,FunctionDef method,AggregateTy[] family,Env env=null){
        if(auto forward=cast(LetExp)child) if(auto source=forward.isForward(true)) child=source;
        auto index=cast(IndexExp)child;
        if(index) child=index.e;
        auto edge=cast(FieldExp)child;
        if(!edge || !isReceiver(edge.e,method.context)) return false;
        if(env !is null){
            auto base=edge.e;
            while(auto ann=cast(TypeAnnotationExp)base) base=ann.e;
            auto receiver=cast(Identifier)base;
            if(!receiver || splitValue(receiver.meaning,env)!=methodReceivers[method]) return false;
        }
        auto field=cast(VarDecl)edge.f.meaning;
        return field && isPathEdge(field,family) && (!!index == !!cast(ArrayTy)field.vtype);
    }

    private bool usesHeight(AggregateTy[] family){
        if(!family.length) return false;
        if(auto exists=family[0].decl in heightWitnesses) return *exists;
        bool needed;
        foreach(node;family) foreach(member;node.decl.body_.s){
            auto fd=cast(FunctionDef)member;
            if(!fd || fd.isSquare || fd.isConstructor || changesReceiver(fd)) continue;
            if(containsInScope(fd.body_,(Expression e){
                auto call=cast(CallExp)e;
                if(!call || receiverMethod(call) !is fd) return false;
                return smallerReceiver((cast(FieldExp)call.e).e,fd,family);
            })) needed=true;
        }
        return heightWitnesses[family[0].decl]=needed;
    }

    private size_t labelFields(AggregateTy node,AggregateTy[] family){
        size_t n=usesHeight(family)?1:0;
        foreach(field;recordFields(node)) if(!isPathEdge(field,family)||cast(ArrayTy)field.vtype) ++n;
        return n;
    }

    private string recordHeight(string value,AggregateTy kind,AggregateTy[] family){
        return argAt(observePath(value,kind,family,emptyPath(family)),0,labelFields(kind,family));
    }

    private bool boundedRecordTraversal(Expression body){
        foreach(method,_;recursiveMethods){
            auto family=pathFamily(recordOf(method.context.vtype));
            if(!usesHeight(family)) continue;
            if(containsInScope(body,(Expression e){
                auto call=cast(CallExp)e;
                return call && receiverMethod(call) is method && smallerReceiver((cast(FieldExp)call.e).e,method,family);
            })) return true;
        }
        return false;
    }

    private string constructedHeight(AggregateTy node,AggregateTy[] family,string[] values){
        string maxHeight;
        foreach(j,field;recordFields(node)) if(isPathEdge(field,family)){
            auto child=values[j], kind=pathChild(field);
            string contribution;
            if(cast(ArrayTy)field.vtype){
                auto f=fresh(), n=fresh(), prev="("~n~" sub 1)";
                auto count=recordHeight(arrayEntry(child,prev),kind,family);
                contribution="(μ("~f~":ℕ→ℕ).λ("~n~":ℕ).if "~n~"=0 then (0:ℕ) else floorN(max("~f~"("~prev~"),"~count~")))("~arrayLength(child)~")";
            }else contribution=recordHeight(child,kind,family);
            maxHeight=maxHeight?"floorN(max("~maxHeight~","~contribution~"))":contribution;
        }
        return maxHeight?"(1+"~maxHeight~")":"(1:ℕ)";
    }

    private string pathLabel(AggregateTy node,AggregateTy[] family, Env env){
        string[] fields;
        if(usesHeight(family)) fields~="ℕ";
        foreach(field;recordFields(node)){
            if(!isPathEdge(field,family)) fields~=typeName(field.vtype,env);
            else if(cast(ArrayTy)field.vtype) fields~="ℕ";
        }
        return packType(fields);
    }

    private bool singleEdge(AggregateTy[] family){
        foreach(node;family){
            size_t edges;
            foreach(f;recordFields(node)) if(isPathEdge(f,family) && ++edges>1) return false;
        }
        return true;
    }

    private string stepType(AggregateTy[] family){ return singleEdge(family)?"ℕ":"(ℕ^2)"; }
    private string pathType(AggregateTy[] family){ return arrayType(stepType(family)); }
    private string emptyPath(AggregateTy[] family){ return "((0:ℕ),λ("~fresh()~":ℕ).undefined("~stepType(family)~"))"; }

    private string familyType(AggregateTy[] family,Env env){
        string[] functions;
        foreach(node;family) functions~="("~pathType(family)~"→"~pathLabel(node,family,env)~")";
        return packType(functions);
    }

    private size_t kindIndex(AggregateTy node,AggregateTy[] family){
        foreach(i,t;family) if(node is t) return i;
        assert(0,"a path observation must name a member of the recursive family");
    }

    private string observePath(string value,AggregateTy kind,AggregateTy[] family,string path){
        return "("~argAt(value,kindIndex(kind,family),family.length)~")("~path~")";
    }

    private string packNode(AggregateTy node,AggregateTy[] family,string[] values,Env env){
        auto fields=recordFields(node);
        string[] labels;
        if(usesHeight(family)) labels~=constructedHeight(node,family,values);
        foreach(i,field;fields){
            if(!isPathEdge(field,family)) labels~=values[i];
            else if(cast(ArrayTy)field.vtype) labels~=arrayLength(values[i]);
        }
        string[] functions;
        foreach(kind;family){
            auto path=fresh(), step=fresh();
            auto label=pathLabel(kind,family,env);
            auto missing="undefined("~label~")";
            auto cases=missing;
            auto one=singleEdge(family);
            auto slot="get("~step~",0)", i=one?step:"get("~step~",1)";
            auto tail=arraySlice(path,"1",arrayLength(path),stepType(family));
            foreach_reverse(j,field;fields){
                if(!isPathEdge(field,family)) continue;
                auto child=values[j];
                auto valid=one?"":text(slot,"=",j,"∧");
                if(cast(ArrayTy)field.vtype){valid~=i~"<"~arrayLength(child);child=arrayEntry(child,i);}
                else valid~=i~"=0";
                cases="(if "~valid~" then "~observePath(child,kind,family,tail)~" else "~cases~")";
            }
            auto nonempty="(λ("~step~":"~stepType(family)~")."~cases~")("~arrayEntry(path,"0")~")";
            auto here=kind is node?"("~pack(labels)~":"~label~")":missing;
            functions~="(λ("~path~":"~pathType(family)~").(if "~arrayLength(path)~"=0 then "~here~" else "~nonempty~"))";
        }
        return pack(functions);
    }

    private string subtree(string value,size_t field,string index,AggregateTy[] family){
        string[] functions;
        foreach(kind;family){
            auto path=fresh();
            auto step=singleEdge(family)?index:text("((",field,":ℕ),(",index,":ℕ))");
            auto prefixed=makeArray("1+"~arrayLength(path),stepType(family),
                (i)=>"(if "~i~"=0 then "~step~" else "~arrayEntry(path,"("~i~" sub 1)")~")");
            functions~="(λ("~path~":"~pathType(family)~")."~observePath(value,kind,family,prefixed)~")";
        }
        return pack(functions);
    }

    private string pathField(AggregateTy node,AggregateTy[] family,string value,size_t index,Env env){
        auto fields=recordFields(node), field=fields[index];
        if(isPathEdge(field,family) && !cast(ArrayTy)field.vtype) return subtree(value,index,"0",family);
        size_t count=usesHeight(family)?1:0, slot;
        foreach(i,f;fields){
            if(isPathEdge(f,family) && !cast(ArrayTy)f.vtype) continue;
            if(i==index) slot=count;
            ++count;
        }
        auto leaf=argAt(observePath(value,node,family,emptyPath(family)),slot,count);
        if(!isPathEdge(field,family)) return leaf;
        return makeArray(leaf,familyType(family,env),(i)=>subtree(value,index,i,family));
    }
}
