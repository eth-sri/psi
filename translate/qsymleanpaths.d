// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleanpaths;

// Interpret a family of recursive declarations by its finite observations.
// A field which is itself a child has no label slot. A row of children
// contributes just its length. This breaks the cycle in the Lean carrier.
mixin template LeanPaths() {
    import ast.declaration, ast.expression, ast.type;
    import std.conv : text;
    bool recordPaths, recordHeights;

    private Expression[] labelTypes(AggregateTy node,AggregateTy[] family) {
        unions=recordPaths=true;
        Expression[] types;
        if(usesHeight(family)) { recordHeights=true; types~=ℕt(); }
        foreach(field;recordFields(node)) {
            if(!isPathEdge(field,family)) types~=field.vtype.eval();
            else if(cast(ArrayTy)field.vtype) types~=ℕt();
        }
        return types;
    }

    // All observers have the same domain, so their product has the
    // homogeneous suffix determined by their result types.
    private ITupleTy observers(AggregateTy[] family) {
        Expression[] types;
        foreach(kind;family) {
            auto fields=labelTypes(kind,family);
            types~=fields.length==1 ? fields[0] : tupleTy(fields);
        }
        return tupleTy(types).isTupleTy;
    }

    private string stepCarrier(AggregateTy[] family) {
        return singleEdge(family) ? "ℕ" : "(Fields 2 ℕ)";
    }

    private string pathCarrier(AggregateTy[] family,bool parameter) {
        auto labels=observers(family);
        auto step=stepCarrier(family);
        string arrow(size_t i) {
            if(parameter) {
                auto domain=parameterType(arrayTy(singleEdge(family) ? ℕt() : tupleTy([ℕt(),ℕt()])));
                return "(.arrow " ~ domain ~ " " ~ parameterType(labels[i]) ~ ")";
            }
            return "(Row " ~ step ~ " → Option " ~ carrier(labels[i]) ~ ")";
        }
        if(family.length==1) return arrow(0);
        auto j=suffixStart(labels);
        auto ty=parameter ? text("(.vector ",arrow(j)," ",family.length-j,")")
                          : text("(Fields ",family.length-j," ",arrow(j),")");
        foreach_reverse(i;0..j)
            ty=parameter ? paren(".pair " ~ arrow(i) ~ " " ~ ty) : paren(arrow(i) ~ " × " ~ ty);
        return ty;
    }

    private string observer(ITupleTy labels,string value,size_t i) {
        return labels.length==1 ? value : projection(labels,value,i,true);
    }

    private string labelAtRoot(AggregateTy node,AggregateTy[] family,string value,size_t slot) {
        auto labels=observers(family);
        auto k=kindIndex(node,family);
        auto root="recordObserve " ~ paren(observer(labels,value,k)) ~ " (packMember (some 0) (some fun _ => none))";
        return labelFields(node,family)==1 ? root : projection(labels[k].isTupleTy,root,slot,true);
    }

    private string nodeHeight(AggregateTy node,AggregateTy[] family,string[] values) {
        string maximum;
        foreach(i,field;recordFields(node)) if(isPathEdge(field,family)) {
            auto kind=pathChild(field);
            string h;
            if(cast(ArrayTy)field.vtype) {
                auto child=fresh();
                h="recordRowHeight " ~ paren(values[i]) ~ " (fun " ~ child ~ " => " ~ labelAtRoot(kind,family,child,0) ~ ")";
            } else h=labelAtRoot(kind,family,values[i],0);
            maximum=maximum ? "recordMaximum " ~ paren(maximum) ~ " " ~ paren(h) : h;
        }
        return maximum ? "addN (some 1) " ~ paren(maximum) : "some 1";
    }

    private string pathNode(AggregateTy node,AggregateTy[] family,string[] values) {
        auto labels=observers(family);
        auto fields=recordFields(node);
        string[] slots;
        if(usesHeight(family)) slots~=nodeHeight(node,family,values);
        foreach(i,field;fields) {
            if(!isPathEdge(field,family)) slots~=values[i];
            else if(cast(ArrayTy)field.vtype) slots~="rowLength " ~ paren(values[i]);
        }
        auto root=!slots.length ? "some ()" : slots.length==1 ? slots[0]
            : product(labels[kindIndex(node,family)].isTupleTy,slots);
        string[] fs;
        foreach(k,kind;family) {
            auto step=fresh(), tail=fresh();
            auto index=singleEdge(family) ? "some " ~ step : "readField (some " ~ step ~ ") 1" ~ validLiteral;
            string cases="none";
            foreach_reverse(j,field;fields) if(isPathEdge(field,family)) {
                auto child=values[j];
                string valid;
                if(cast(ArrayTy)field.vtype) {
                    valid="Functions.ltN.apply " ~ paren(index) ~ " (rowLength " ~ paren(child) ~ ")";
                    child="readEntry " ~ paren(child) ~ " " ~ paren(index);
                } else valid="Value.not (nonzeroZ (toInt " ~ paren(index) ~ "))";
                if(!singleEdge(family)) {
                    auto tag="toInt (readField (some " ~ step ~ ") 0" ~ validLiteral ~ ")";
                    auto test=j ? text("eqZ (",tag,") (some ",j,")") : "Value.not (nonzeroZ " ~ paren(tag) ~ ")";
                    valid="Value.and " ~ paren(test) ~ " " ~ paren(valid);
                }
                auto descend="recordObserve " ~ paren(observer(labels,child,k)) ~ " " ~ tail;
                cases="RowChoice.select " ~ paren(valid) ~ " " ~ paren(descend) ~ " " ~ paren(cases);
            }
            fs~="recordObserver (σ := " ~ stepCarrier(family) ~ ") (α := " ~ carrier(labels[k]) ~ ") " ~
                paren(node is kind ? root : "none") ~ " (fun " ~ step ~ " " ~ tail ~ " => " ~ cases ~ ")";
        }
        return fs.length==1 ? fs[0] : product(labels,fs);
    }

    private string projectMember(Expression ty,string value,size_t j) {
        auto node=recordOf(ty);
        auto family=pathFamily(node);
        if(!family.length) return projection(recordShape(ty).isTupleTy,value,j);
        auto labels=observers(family);
        auto fields=recordFields(node), field=fields[j];
        string child(string index) {
            auto step=singleEdge(family) ? index : text("fields 2 [some ",j,", ",index,"] rfl");
            string[] fs;
            foreach(k;0..family.length) fs~="recordSubtree " ~ paren(observer(labels,value,k)) ~ " " ~ paren(step);
            return fs.length==1 ? fs[0] : product(labels,fs);
        }
        if(isPathEdge(field,family) && !cast(ArrayTy)field.vtype) return child("some 0");
        size_t slot=usesHeight(family) ? 1 : 0;
        foreach(f;fields[0..j]) if(!isPathEdge(f,family) || cast(ArrayTy)f.vtype) ++slot;
        auto leaf=labelAtRoot(node,family,value,slot);
        if(!isPathEdge(field,family)) return leaf;
        auto i=fresh();
        return "recordChildren " ~ paren(leaf) ~ " (fun " ~ i ~ " => " ~ child("some " ~ i) ~ ")";
    }
}
