module qsymrecursive;

// A node in a positive recursive family is observed by following a finite path.
// One function per nominal node kind returns its nonrecursive fields and the
// lengths of recursive child arrays. Its domain contains exactly the paths to
// that kind. Children can therefore be recovered, also for empty arrays.
mixin template QRecursiveRecords(){
    import ast.declaration, ast.expression, ast.type;
    import std.conv : text;

    private bool smallerReceiver(Expression child,FunctionDef method,AggregateTy[] family,Env env=null){
        auto edge=receiverEdge(child,method,family);
        if(!edge) return false;
        if(env !is null){
            auto base=edge.e;
            while(auto ann=cast(TypeAnnotationExp)base) base=ann.e;
            auto receiver=cast(Identifier)base;
            if(!receiver || splitValue(receiver.meaning,env)!=methodReceivers[method]) return false;
        }
        return true;
    }

    private string recordHeight(string value,AggregateTy kind,AggregateTy[] family){
        return argAt(observePath(value,kind,family,emptyPath(family)),0,labelFields(kind,family));
    }

    private bool boundedRecordTraversal(Expression body){
        return traversesChildren(body,recursiveMethods);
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

    private string stepType(AggregateTy[] family){ return singleEdge(family)?"ℕ":"(ℕ^2)"; }
    private string pathType(AggregateTy[] family){ return arrayType(stepType(family)); }
    private string emptyPath(AggregateTy[] family){ return "((0:ℕ),λ("~fresh()~":ℕ).undefined("~stepType(family)~"))"; }

    private string familyType(AggregateTy[] family,Env env){
        string[] functions;
        foreach(node;family) functions~="("~pathType(family)~"→"~pathLabel(node,family,env)~")";
        return packType(functions);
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

    import qsym.binding : BoundOp, BoundTerm;
    import qsym.functional : FunctionSyntax, FunctionResult;
    import qsym.ir : Arena;

    // A chain of direct recursive fields is encoded as a function on
    // paths. Read the labels along its unique edge and keep the open
    // remainder as an input parameter, never as an invented terminator.
    // These finite observations alone would not justify equality on
    // arbitrary paths. Rebuild the observer with packNode and require
    // agreement on the entire term, including invalid-path guards.
    string displayRecord(FunctionDef fd,Arena arena,FunctionSyntax syntax,FunctionResult law,
                         BoundTerm point,scope string delegate(BoundTerm) display) {
        import std.array : join;
        import std.exception : enforce;
        auto root=recordOf(fd.ret);
        if(!root) return null;
        auto family=pathFamily(root);
        if(family.length!=1 || !singleEdge(family)) return null;
        auto fields=recordFields(root);
        auto count=labelFields(root,family);
        auto b=law.bindings;
        string[] names;
        size_t edge;
        foreach(i,f;fields) {
            names~=fresh();
            if(isPathEdge(f,family)) {
                if(cast(ArrayTy)f.vtype) return null;
                edge=i;
            }
        }

        BoundTerm normal(BoundTerm value) {
            auto r=b.normalize(value,4096,true);
            enforce(!r.exhausted,"record display reduction budget exceeded");
            return r.output;
        }
        // A checked constructor and one read back through closedTerm
        // can normalize zero tests on opposite sides of the ℕ → ℤ cast.
        // Composing observers also changes the grouping of Value.and.
        // Match modulo these two equalities only. A failing conjunct
        // makes order significant, so never commute tests.
        bool agrees(BoundTerm x,BoundTerm y) {
            import qsym.ir : Op, Builtin;
            bool isOp(uint id,Builtin op) {
                auto n=b.node(b.at(id));
                return n.op==BoundOp.primitive && arena.view(arena.at(n.data)).op==Op.builtin
                    && arena.view(arena.at(n.data)).value==op;
            }
            uint naturalTest(uint id) {
                if(isOp(id,Builtin.nonzeroN)) return b.node(b.at(id)).a;
                if(isOp(id,Builtin.nonzeroZ)) {
                    auto a=b.node(b.at(id)).a;
                    if(isOp(a,Builtin.castNZ)) return b.node(b.at(a)).a;
                }
                return uint.max;
            }
            bool conjunction(uint id) {
                auto n=b.node(b.at(id));
                return n.op==BoundOp.primitive && arena.view(arena.at(n.data)).op==Op.and_;
            }
            // Bound the work even for a shared DAG with many identical
            // branches. On exhaustion the original path display survives.
            uint budget=16384;
            void factors(uint id,ref uint[] all) {
                enforce(budget,"record guard comparison budget exceeded");
                --budget;
                if(!conjunction(id)) { all~=id; return; }
                auto n=b.node(b.at(id));
                factors(n.a,all);
                factors(n.b,all);
            }
            bool same(uint i,uint j) {
                if(i==j) return true;
                if(i==uint.max || j==uint.max) return false;
                enforce(budget,"record comparison budget exceeded");
                --budget;
                auto l=b.node(b.at(i)), r=b.node(b.at(j));
                if(l.op!=r.op || l.context!=r.context || l.type!=r.type) return false;
                if(l.data!=r.data) {
                    auto a=naturalTest(i),d=naturalTest(j);
                    return a!=uint.max && d!=uint.max && same(a,d);
                }
                if(conjunction(i)) {
                    uint[] left,right;
                    factors(i,left);
                    factors(j,right);
                    if(left.length!=right.length) return false;
                    foreach(k,v;left) if(!same(v,right[k])) return false;
                    return true;
                }
                return same(l.a,r.a) && same(l.b,r.b) && same(l.c,r.c);
            }
            return same(x.id,y.id);
        }
        // Keep fields in declaration order. Only labels occupy slots in
        // the observation, regardless of where the child was declared.
        auto constructor=packNode(root,family,names,null);
        foreach_reverse(i,f;fields)
            constructor="(λ("~names[i]~":"~typeName(f.vtype,null)~")."~constructor~")";
        auto encode=syntax.closedTerm(arena,b,constructor);
        auto hole=b.push(b.empty(),b.type(point));
        auto plug=b.rename(normal(encode),hole,null);
        BoundTerm prefix;
        BoundTerm[][] spine;
        enum maxNodes=32;
        foreach(depth;0..maxNodes+1) {
            auto path=depth ? arrayInit(text(depth),"0","ℕ") : emptyPath(family);
            auto label=normal(b.apply(point,syntax.closedTerm(arena,b,path)));
            auto node=b.node(label);
            if(node.op==BoundOp.apply && b.node(b.at(node.a)).op==BoundOp.global &&
               b.type(b.at(node.a))==b.type(point)) {
                if(!spine.length) return null;
                auto tail=b.at(node.a);
                auto value=display(tail);
                bool nominal;
                foreach(p;fd.params)
                    if(value==p.getName && recordOf(p.vtype) is root) nominal=true;
                if(!nominal) return null;

                // A fold can compose open constructors before the input
                // is supplied. Straight-line code also admits inside-out
                // reduction. Partial guards may associate differently.
                auto wanted=normal(point);
                bool matches=agrees(normal(b.apply(prefix,tail)),wanted);
                auto raw=encode;
                foreach(f;fields) raw=b.at(b.node(raw).a);
                foreach_reverse(row;spine) {
                    row[edge]=tail;
                    string[] shown;
                    foreach(j,v;row) {
                        shown~="."~fields[j].getName~" ↦ "~(j==edge ? value : display(v));
                    }
                    value="{"~shown.join(",")~"}";
                    if(!matches) {
                        import std.algorithm : reverse;
                        reverse(row);
                        tail=normal(b.substitute(raw,b.empty(),row));
                    }
                }
                return matches || agrees(tail,wanted) ? value : null;
            }
            if(depth==maxNodes || node.op==BoundOp.bottom) return null;
            auto values=new BoundTerm[fields.length];
            auto frame=plug;
            size_t slot=usesHeight(family)?1:0;
            foreach(i,f;fields) {
                if(i==edge) {
                    frame=b.apply(frame,b.variable(hole,0));
                    continue;
                }
                auto index=b.scalar(b.empty(),arena.natural_(slot++));
                values[i]=count==1 ? label : normal(b.get(label,index));
                frame=b.apply(frame,b.rename(values[i],hole,null));
            }
            if(prefix!=BoundTerm.init) frame=b.apply(b.rename(prefix,hole,null),frame);
            prefix=normal(b.lambda(frame));
            spine~=values;
        }
        return null;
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
