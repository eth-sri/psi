// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymarrays;

// PSI arrays carry their length at run time. The lookup function is partial
// outside that length, so identical finite arrays have identical lookups.
mixin template QArrays() {
    import ast.declaration : Declaration;
    import ast.expression : Expression, FieldExp, ForExp, Identifier, IndexExp, TypeAnnotationExp, TypeAnnotationType, VectorExp;
    import ast.type : ArrayTy, VectorTy, ℕt, isSubtype;
    import std.conv : text;

    static string arrayType(string elementType) {
        return "(ℕ×(ℕ→" ~ elementType ~ "))";
    }

    static string arrayLength(string a) { return "get(" ~ a ~ ",0)"; }

    static string arrayEntry(string a, string i) { return "(get(" ~ a ~ ",1))(" ~ i ~ ")"; }

    private struct ArrayLocation {
        string root;
        Declaration[] fields;
    }
    private struct BoundedIndex {
        ArrayLocation array;
        string index;
    }
    private BoundedIndex[] boundedIndices;

    private ArrayLocation arrayLocation(Expression e,Env env){
        if(auto id=cast(Identifier)e) return ArrayLocation(splitValue(id.meaning,env));
        if(auto field=cast(FieldExp)e) if(field.f.meaning){
            auto loc=arrayLocation(field.e,env);
            if(loc.root) loc.fields~=field.f.meaning;
            return loc;
        }
        return ArrayLocation.init;
    }

    private static Expression arraySource(Expression e){
        while(auto annotation=cast(TypeAnnotationExp)e){
            if(annotation.annotationType!=TypeAnnotationType.annotation) break;
            e=annotation.e;
        }
        return e;
    }

    private static bool emptyArray(Expression e){
        auto vector=cast(VectorExp)arraySource(e);
        return vector && !vector.e.length;
    }

    // Associate a length with the already evaluated SSA value, not its
    // declaration. A branch with an unknown size invalidates a joined
    // range. Only a singleton range may determine the loop trip count.
    private struct ArraySizes {
        size_t first,last;

        void include(ArraySizes other){
            import std.algorithm : min,max;
            first=min(first,other.first);
            last=max(last,other.last);
        }
    }
    private ArraySizes[string] arraySizes;

    private bool staticArraySize(Expression e, Env env, out size_t n){
        ArraySizes range;
        if(!arraySizeRange(e,env,range) || range.first!=range.last) return false;
        n=range.first;
        return true;
    }

    private bool arraySizeRange(Expression e, Env env, out ArraySizes sizes){
        import ast.expression : CallExp, CatExp, TupleExp;
        import ast.semantic_ : isPreludeSymbol;
        e=arraySource(e);
        if(auto id=cast(Identifier)e){
            if(auto length=splitValue(id.meaning,env) in arraySizes){
                sizes=*length;
                return true;
            }
        }
        if(auto fields=e.type.isTupleTy){
            sizes=ArraySizes(fields.length,fields.length);
            return true;
        }
        if(auto vector=cast(VectorExp)e){
            sizes=ArraySizes(vector.e.length,vector.e.length);
            return true;
        }
        if(auto cat=cast(CatExp)e){
            ArraySizes l,r;
            if(!arraySizeRange(cat.e1,env,l) || !arraySizeRange(cat.e2,env,r) || l.last>size_t.max-r.last)
                return false;
            sizes=ArraySizes(l.first+r.first,l.last+r.last);
            return true;
        }
        auto call=cast(CallExp)e;
        if(!call || call.isSquare || !cast(ArrayTy)e.type) return false;
        auto callee=call.e;
        if(auto inst=cast(CallExp)callee) if(inst.isSquare) callee=inst.e;
        auto id=cast(Identifier)callee;
        if(!id) return false;
        // The checker's zero-filled one-argument array has no declaration.
        auto args=cast(TupleExp)call.arg;
        size_t n;
        if(!id.meaning && id.name=="array"){
            if(!staticNatural(call.arg,env,n)) return false;
        }else if(isPreludeSymbol(id)!="array" || !args || args.e.length!=2 ||
                 !staticNatural(args.e[0],env,n)) return false;
        sizes=ArraySizes(n,n);
        return true;
    }

    // Compare sums of array lengths after both operands have been evaluated.
    // The lookup functions play no part in the size. Keep multiplicity and
    // use SSA identities so two draws or two versions of an array cannot be
    // identified just because their source text is the same.
    private string arraySizeComparison(Expression left, Expression right, string cmp, Env env){
        import ast.expression : AddExp, CatExp;
        // A mutating method can change the receiver between two cached
        // operands. Its final environment need not describe the left side.
        if(left in methodOperands || right in methodOperands) return null;
        struct Size {
            ArrayLocation[] arrays;
            size_t fixed;
            bool add(size_t n){
                if(n > size_t.max-fixed) return false;
                fixed+=n;
                return true;
            }
        }
        bool length(Expression e, ref Size size){
            e=arraySource(e);
            if(auto cat=cast(CatExp)e)
                return length(cat.e1,size) && length(cat.e2,size);
            if(auto vec=cast(VectorExp)e) return size.add(vec.e.length);
            if(auto fields=e.type.isTupleTy) return size.add(fields.length);
            if(!cast(ArrayTy)e.type) return false;
            auto loc=arrayLocation(e,env);
            if(!loc.root) return false;
            size.arrays~=loc;
            return true;
        }
        bool sum(Expression e, ref Size size){
            if(auto field=cast(FieldExp)e)
                return field.f.name=="length" && !field.f.meaning && length(field.e,size);
            if(auto add=cast(AddExp)e)
                return sum(add.e1,size) && sum(add.e2,size);
            size_t n;
            return staticNatural(e,env,n) && size.add(n);
        }
        Size a,b;
        if(!sum(left,a) || !sum(right,b) || !(a.arrays.length || b.arrays.length)) return null;
        size_t common;
        foreach(x;a.arrays) foreach(i,y;b.arrays) if(x==y){
            b.arrays[i]=b.arrays[$-1];
            b.arrays.length--;
            common++;
            break;
        }
        bool le=common==a.arrays.length && a.fixed<=b.fixed;
        bool ge=!b.arrays.length && b.fixed<=a.fixed;
        bool lt=le && a.fixed<b.fixed;
        bool gt=ge && b.fixed<a.fixed;
        if(cmp=="=" || cmp=="≠"){
            if(le && ge) return cmp=="=" ? "true" : "false";
            if(lt || gt) return cmp=="=" ? "false" : "true";
        }
        if(cmp=="≤" && (le || gt)) return le ? "true" : "false";
        if(cmp=="≥" && (ge || lt)) return ge ? "true" : "false";
        if(cmp=="<" && (lt || ge)) return lt ? "true" : "false";
        if(cmp==">" && (gt || le)) return gt ? "true" : "false";
        return null;
    }

    // A unit-step range starting at a nonnegative integer visits precisely
    // indices below the captured upper bound. Identify the array by its SSA
    // value and nominal field path so rebinding it invalidates the fact.
    private string inRangeBody(ForExp loop, Env before, Env current, string delegate(Env) body){
        auto range=loop.aggr.isRange;
        auto left=range.left.asIntegerConstant(true);
        auto length=cast(FieldExp)range.right;
        if(!length || length.f.meaning || length.f.name!="length" || !cast(ArrayTy)length.e.type ||
           range.step || !range.rightExclusive || !left || left.get()<0) return body(current);
        auto array=arrayLocation(length.e,before);
        auto index=splitValue(loop.loopVar,current);
        if(!array.root || !index) return body(current);
        auto old=boundedIndices;
        boundedIndices~=BoundedIndex(array,index);
        scope(exit) boundedIndices=old;
        return body(current);
    }

    private bool boundsFollowFromLoop(IndexExp access,Env env){
        auto index=cast(Identifier)access.a;
        if(!index) return false;
        auto t=typeName(index.type,env);
        if(t!="ℕ" && t!="ℤ") return false;
        auto value=splitValue(index.meaning,env);
        auto loc=arrayLocation(access.e,env);
        if(!loc.root || !value) return false;
        foreach(b;boundedIndices) if(b.index==value && b.array==loc) return true;
        return false;
    }

    // Omitting a PSI assertion does not extend the domain of a lookup.
    // Keep the partial functions used to represent arrays unchanged.
    private string guardBounds(string condition, string value, string resultType) {
        import astopt : noBoundsCheck;
        if (noBoundsCheck) return value;
        return "(if " ~ condition ~ " then " ~ value ~ " else " ~ fault(resultType) ~ ")";
    }

    // A statically invalid tuple index cannot be used to generate a
    // projection, even if bounds checking is off.
    private string boundsFailure(string resultType) {
        import astopt : noBoundsCheck;
        return noBoundsCheck ? point("undefined(" ~ resultType ~ ")") : fault(resultType);
    }

    string checkedArrayIndex(string a, string v, Expression indexType, Env env,
                             string resultType, string delegate(string) k) {
        bool natural = isSubtype(indexType, ℕt());
        auto i = natural ? coerceValue(v, indexType, ℕt(), env) : "floorN(" ~ v ~ ")";
        auto ok = i ~ "<" ~ arrayLength(a);
        if (!natural) ok = "0≤" ~ v ~ "∧inZ(" ~ v ~ ")∧" ~ ok;
        return guardBounds(ok, k(i), resultType);
    }

    private string makeArray(string size, string elementType, string delegate(string) atIndex) {
        auto i = fresh();
        return "((" ~ size ~ ":ℕ),λ(" ~ i ~ ":ℕ).(if " ~ i ~ "<(" ~ size ~ ":ℕ) then "
             ~ atIndex(i) ~ " else undefined(" ~ elementType ~ ")))";
    }

    string arrayInit(string size, string value, string elementType) {
        return makeArray(size, elementType, (i) => value);
    }

    // The assignment translation checks the index before constructing the
    // updated value. Existing closures and arrays keep the old lookup.
    string arrayReplace(string a, string index, string value, string elementType) {
        return makeArray(arrayLength(a), elementType, (i) =>
            "(if " ~ i ~ "=" ~ index ~ " then " ~ value ~ " else " ~ arrayEntry(a,i) ~ ")");
    }

    string arrayConcat(string a, string b, string elementType) {
        auto n = arrayLength(a);
        return makeArray("(" ~ n ~ "+" ~ arrayLength(b) ~ ")", elementType, (i) =>
            "(if " ~ i ~ "<" ~ n ~ " then " ~ arrayEntry(a,i) ~ " else "
                  ~ arrayEntry(b,"(" ~ i ~ " sub " ~ n ~ ")") ~ ")");
    }

    // Called after checking the half-open PSI slice bounds.
    string arraySlice(string a, string start, string end, string elementType) {
        return makeArray("(" ~ end ~ " sub " ~ start ~ ")", elementType,
            (i) => arrayEntry(a, "(" ~ start ~ "+" ~ i ~ ")"));
    }

    // A vector literal in an array context builds the canonical finite lookup
    // directly. Every element is evaluated once in source order, even when
    // accesses are repeated or the resulting array is immediately discarded.
    private string literalArray(Expression e, Expression wanted, Env env, string delegate(string) use) {
        auto vector = cast(VectorExp)e;
        auto array = cast(ArrayTy)wanted;
        if (!vector || !array) return null;
        auto elem = typeName(array.next, env);
        string collect(size_t k, string[] values) {
            if (k < vector.e.length)
                return bindAs(vector.e[k], array.next, env, (string v) => collect(k + 1, values ~ v));
            auto lookup = makeArray(text(k), elem, (string index) {
                if (!k) return "undefined(" ~ elem ~ ")";
                auto result = values[$ - 1];
                foreach_reverse (i; 0 .. k - 1)
                    result = text("(if ", index, "=", i, " then ", values[i], " else ", result, ")");
                return "(" ~ result ~ ":" ~ elem ~ ")";
            });
            return use(lookup);
        }
        return collect(0, []);
    }

    string arrayCoercion(string v, Expression from, ArrayTy to, Env env) {
        auto elem = typeName(to.next, env);
        if (auto a = cast(ArrayTy)from) {
            return makeArray(arrayLength(v), elem, (i) => coerceValue(arrayEntry(v,i), a.next, to.next, env));
        }
        if (auto vec = cast(VectorTy)from) {
            string size;
            if (auto n = vec.num.asIntegerConstant()) size = text(n.get());
            else size = trivial(vec.num, env);
            if (!size) throw new Exception(text("unknown vector length in array conversion: ", vec.num));
            return makeArray(size, elem, (i) => coerceValue("get(" ~ v ~ "," ~ i ~ ")", vec.next, to.next, env));
        }
        if (auto fields = from.isTupleTy) {
            return makeArray(text(fields.length), elem, (i) {
                auto item = "undefined(" ~ elem ~ ")";
                foreach_reverse (j; 0 .. fields.length) {
                    auto value = coerceValue(text("get(", v, ",", j, ")"), fields[j], to.next, env);
                    item = text("(if ", i, "=", j, " then ", value, " else ", item, ")");
                }
                return item;
            });
        }
        throw new Exception(text("cannot convert ", from, " to ", to));
    }
}
