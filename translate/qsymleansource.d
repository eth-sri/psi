// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymleansource;

import ast.declaration, ast.expression, ast.type;
import ast.semantic_ : BuiltIn, isBuiltIn, isBuiltInCall, isPreludeCall, isOpAssignExp, typeForDecl;
import qsymshape : rowProducer, groupedRow, compactRow, keepRowLoop, keepBranchingLoop, loopUnrollThreshold, shortRangeCount, LoopBudget, VectorFill, vectorFill;
import std.array : join, replace;
import std.conv : text;
import std.exception : enforce;

// This interpreter of the checked AST has no access to the translation, the
// simplifier, or their results. Each use of a PSI local refers to its Lean
// binder. Arithmetic returns partial values and sampling is call by value.
struct Source {
    string declarations;
    string run;
    string[] rankProofs;
    bool continuous, recursive, countedLoop, unions, ranges, wideInteger, literals, slices, bitwise, signedPower, promotedProjection, fixedComprehensions, tupleRows, rowSplits, checkedLets, promotedState, promotedField;
    string[] stateHelpers;
    bool locations, retry, recordPaths, recordHeights, computedRange, uniformGuards, queryVisits;
    string repeatConversion;
    bool literalSlice, jointObservation, naturalCounter, strictScore, locationValues;
    // Leading assignments, in continuation construction order. A true
    // entry denotes an assignment preceded by a checked bounds test.
    bool[] assignmentGuards;
}

Source leanSource(FunctionDef fd, bool checked, bool success, bool presentation, bool preferRowLoops=false,
                  bool explicitKernel=false) {
    auto p = new SourceWriter;
    p.preferRowLoops = preferRowLoops;
    p.explicitKernel = explicitKernel;
    p.checked = checked;
    if(preferRowLoops) p.fill=vectorFill(fd);
    auto output = p.fill.output ? p.fill.output : groupedRow(fd) ? arrayTy((cast(VectorTy)fd.ret).next) : fd.ret;
    auto body = p.functionBody(fd,null,false,null,null,output);
    auto ty = p.carrier(output);
    auto value = checked ? "Checked " : "Program ";
    auto run = "source.run";
    if (checked && success) run = fd.ret is ℝ() ? "(successesReal source).run" : "(successes source).run";
    // Scalar parameters and structured parameters have separate slot
    // numbers. Derive both independently from the entry declaration.
    string binder;
    if (fd.params.length && presentation) {
        // Presentation shows the entire function before applying parameters.
        value=p.carrier(fd.ftype.dom) ~ " → " ~ value;
        run="(some (fun x => (source x).run))";
    } else if (fd.params.length) {
        string[] args;
        auto scalar=p.holes.length+p.externalReals.length;
        size_t structured;
        foreach (param;fd.params) {
            if(auto field=p.scalarField(param.vtype))
                args~=text("some (ξ.",field," ",scalar++,")");
            else
                args~=text("some (γ ",p.parameterType(param.vtype)," ",structured++,")");
        }
        auto arg=fd.isTuple ? p.product(fd.ftype.dom.isTupleTy,args) : args[0];
        body="assign " ~ paren(arg) ~ " " ~ paren(body);
        binder=structured?" (γ : Binding.Globals) (ξ : Env)":" (ξ : Env)";
        run=structured?"(source γ ξ).run":"(source ξ).run";
    }
    string helpers;
    if (p.holes.length || p.externalReals.length) {
        // Named placeholders have whole-program scope. Bind them outside
        // the declared parameters and let helpers close over those names.
        import std.algorithm : sort;
        // A free sym scalar and a PSI placeholder can have the same name.
        string[] names;
        foreach (scope_; [p.holes,p.externalReals])
            foreach (key; scope_.keys.sort) names~=scope_[key];
        string declarations, actuals;
        foreach (i,name;names) {
            declarations ~= " (" ~ name ~ " : ℝ)";
            actuals ~= presentation ? " " ~ name : text(" (ξ.real ",i,")");
        }
        binder=declarations ~ binder;
        if (p.helpers.length) body="let " ~ p.helpers.join("let ") ~ body;
        run=run.replace("source",paren("source" ~ actuals));
        if (presentation) foreach_reverse (name;names)
            run="(some (fun (" ~ name ~ " : ℝ) => " ~ run ~ "))";
    } else if (p.helpers.length)
        helpers="noncomputable def " ~ p.helpers.join("noncomputable def ");
    string repeatConversion;
    // Keep the source program expressed with the ordinary repeatLoop.
    // Expose the implementation as a parameter only when every visit
    // has the same explicit state layout and a fixed unrolling depth.
    bool uniformLayout=p.countedLoop && !p.ranges && !p.wideInteger && !p.signedPower &&
        !p.promotedProjection && !p.promotedState && !p.queryVisits &&
        !p.rankProofs.length && !helpers.length;
    bool packed=uniformLayout && (p.repeatLayout==RepeatLayout.pair || p.repeatLayout==RepeatLayout.single);
    bool naturalCounter=uniformLayout && p.repeatLayout==RepeatLayout.natural;
    auto name=naturalCounter ? "withCounter (readRepeat : Option ℕ → Option ℕ)" : packed ? "withVisits (repeatLoop : PSI.Visits)" : "source";
    // Share one program between the ordinary and the conservative kernel
    // interpretation. ClosedArithmetic.correct transports all arithmetic
    // in the program at once, without reducing classical decisions.
    if(explicitKernel) {
        enforce(name=="source" && !binder.length && !helpers.length,
                "integrated kernel requires a closed source");
        name="withOps (ops : ClosedArithmetic) (complete : Bool)";
        string locals;
        foreach(op; ["powNN","addN","mulN","toInt","toRat","toReal","realOfNat","bitReal",
                     "divQ","addQ","mulQ","addZ","mulZ","negZ","negQ"])
            locals~="let " ~ op ~ " := ops." ~ op ~ "\n";
        body=locals ~ body;
    }
    auto code = helpers ~ "noncomputable def " ~ name ~ binder ~ " : " ~ value ~ ty ~ " :=\n  " ~ indent(body) ~ "\n";
    // The source reads its natural argument unchanged. Only the translated
    // initial state widens it and applies max and floor. Lift the identity
    // across the entire program, even when the repeat is below other draws.
    code=code.replace(counterSlot,naturalCounter ? "readRepeat " : "");
    if(naturalCounter) {
        code~="\nnoncomputable def source := withCounter id\n";
        repeatConversion="Eq.trans (congrArg (fun counter : Option ℕ → Option ℕ => " ~
            run.replace("source","(withCounter counter)") ~ ") repeatCounter_eq) rfl";
    } else if(packed) {
        code~="\nnoncomputable def source := withVisits (@PSI.repeatLoop)\n";
        auto proof=p.repeatLayout==RepeatLayout.single ? "PSI.repeatPackedOne_eq" : "PSI.repeatPacked_eq";
        repeatConversion="Eq.trans (congrArg (fun visit : PSI.Visits => " ~
            run.replace("source","(withVisits (@visit))") ~ ") " ~ proof ~ ") rfl";
    }
    return Source(code,run,helpers?p.rankProofs:null,p.continuous,p.recursive,p.countedLoop,p.unions,p.ranges,p.wideInteger,p.literals,p.slices,p.bitwise,p.signedPower,p.promotedProjection,p.fixedComprehensions,p.tupleRows,p.rowSplits,p.checkedLets,p.promotedState,p.promotedField,helpers?p.stateHelpers:null,p.locations,p.retry,p.recordPaths,p.recordHeights,p.computedRange,p.uniformGuards,p.queryVisits,repeatConversion,p.literalSlice,p.jointObservation,naturalCounter,p.strictScore,p.locationValues,
                  body is p.prefixBody ? p.assignmentGuards : null);
}

private string indent(string s) { return s.replace("\n","\n  "); }
private string paren(string s) { return "(" ~ s ~ ")"; }

private enum RepeatLayout { absent, single, pair, natural, other }
// Resolved once all loop layouts and helper scopes are known.
private enum counterSlot = "@repeatCounter@";

string checkedParameterType(Expression t) {
    auto p = new SourceWriter;
    p.checked = true;
    return p.parameterType(t);
}
string checkedCarrier(Expression t) {
    auto p = new SourceWriter;
    p.checked = true;
    return p.carrier(t);
}

private final class SourceWriter {
    bool explicitKernel;
    RepeatLayout repeatLayout;
    import qsymleanunion : LeanUnions;
    mixin LeanUnions!();
    import qsymleanobserve : LeanObservations;
    mixin LeanObservations!();
    import qsymleanliteral : LeanLiterals;
    mixin LeanLiterals!();
    import qsymleanrecords : LeanRecords;
    mixin LeanRecords!();

    bool computedRange, uniformGuards, queryVisits;
    bool checked, continuous, strictScore, locationValues, recursive, retry, countedLoop, ranges, wideInteger, bitwise, signedPower, promotedProjection, fixedComprehensions, tupleRows, rowSplits, checkedLets, promotedState, promotedField;
    string[] stateHelpers;
    bool slices, literalSlice;
    string[] helpers;
    string[] rankProofs;
    bool[FunctionDef] callbacks;
    string[string] holes, externalReals;
    string[FunctionDef] functions;
    string[Declaration] globals;
    Locals typeBinders;
    bool[FunctionDef] callsSelf, scoped;
    string[FunctionDef] backEdges;
    FunctionDef[] active;
    FunctionDef current;
    uint serial;
    uint budget = 4096;
    alias Locals = string[Declaration];
    alias Then = string delegate(string);
    alias Finish = string delegate(Locals);

    static final class Unsupported : Exception {
        this(string message) { super(message); }
    }
    Unsupported unsupported(Expression e) {
        return new Unsupported(text("PSI source certificate does not yet support ",e.kind," (",typeid(e),") at ",e.loc,
            ". Use --lean-qsym for a translation-only certificate."));
    }
    void visit() { enforce(budget-- != 0, "PSI source certificate exceeds the expression size limit"); }

    // Quoted identifiers preserve Unicode and keywords without allowing a PSI
    // name to introduce syntax. Keep user variables separate from our binders.
    string local(string name,string prefix="psi") {
        import std.string : indexOf;
        enforce(name.indexOf("«") < 0 && name.indexOf("»") < 0 && name.indexOf("\n") < 0 &&
                name.indexOf("\r") < 0, "unsupported Lean identifier");
        // Quoting a reserved word does not make the name fresh in Lean.
        // Prefix all user names so they cannot capture a semantic operator.
        return "«" ~ prefix ~ "_" ~ name ~ "»";
    }
    string fresh() { return text("draw",++serial); }

    // An open witness can still project the previous row after its owner
    // has been reassigned. A second binder of the same name would capture
    // that projection, including reads through another alias of the row.
    string bindingName(string name, Locals env) {
        import std.string : indexOf;
        auto binder=local(name);
        foreach(term;env)
            if(term!=binder && term.indexOf(binder)>=0)
                return local(name,text("updated",++serial));
        return binder;
    }

    // The source carries its domain and indexing proofs at each literal
    // application. Lean checks them against the original argument.
    enum validLiteral=" (of_decide_eq_true rfl)";

    // Use products up to the last run of equal carriers. The remaining
    // fields form one finite function, just like a fixed vector.
    size_t suffixStart(ITupleTy t) {
        if(t.length < 2 || cast(VectorTy)t) return 0;
        auto j=t.length-1;
        auto last=carrier(t[j]);
        while(j && carrier(t[j-1])==last) --j;
        return j;
    }
    string product(ITupleTy t, string[] values) {
        // An empty vector can be discarded, leaving neither an element
        // nor a consumer from which Lean could infer its carrier.
        if(!values.length) if(auto vector=cast(VectorTy)t)
            return "fields (α := " ~ carrier(vector.next) ~ ") 0 [] rfl";
        auto j=suffixStart(t);
        auto xs=text("fields ",values.length-j," [",values[j..$].join(", "),"] rfl");
        foreach_reverse(v;values[0..j]) xs="consField " ~ paren(v) ~ " " ~ paren(xs);
        return xs;
    }
    string projection(ITupleTy t, string v, size_t i, bool indexed=false) {
        auto j=suffixStart(t);
        foreach(k;0..j) {
            if(k==i) return "Option.map Prod.fst " ~ paren(v);
            v="Option.map Prod.snd " ~ paren(v);
        }
        return text(indexed ? "readField " : "fieldAt ",paren(v)," ",i-j,validLiteral);
    }
    string part(ITupleTy fields,string value,size_t start,ITupleTy target) {
        string[] items;
        foreach(j;0..target.length) {
            visit();
            auto from=fields[start+j], to=target[j];
            // A split or slice can widen a projected coordinate. The PSI
            // binder shares the widened value, while qsym projects it at
            // each use. Their conversion needs totality of the widening.
            if(isNumericTy(from) && isNumericTy(from)<isNumericTy(to)) promotedProjection=true;
            items~=widenValue(projection(fields,value,start+j),from,to);
        }
        return product(target,items);
    }
    string scalarField(Expression t) {
        switch(isNumericTy(t)) {
            case NumericType.Bool: return "bool";
            case NumericType.ℕt: return "natural";
            case NumericType.ℤt: return "integer";
            case NumericType.ℚt: return "rational";
            case NumericType.ℝ: return "real";
            default: return null;
        }
    }

    // Read an open product from the typed Lean environment. A runtime
    // array has a length and a single partial lookup. Its contents need
    // not be sampled or materialized to state the source theorem.
    string parameterType(Expression t) {
        if(recordOf(t)) return recordCarrier(t,true);
        t=shape(t);
        if(auto field=scalarField(t)) return "(.scalar ." ~ field ~ ")";
        if(t is unit) return ".unit";
        if(auto arrow=cast(FunTy)t) {
            if(arrow.cod.hasAnyFreeVar(arrow.names)) throw unsupported(t);
            auto result="(.distribution " ~ parameterType(arrow.cod) ~ ")";
            if(checked) result="(.distribution " ~ result ~ ")";
            return "(.arrow " ~ parameterType(arrow.dom) ~ " " ~ result ~ ")";
        }
        if(auto array=cast(ArrayTy)t)
            return "(.pair (.scalar .natural) (.vector (.arrow (.scalar .natural) " ~
                parameterType(array.next) ~ ") 1))";
        if(auto fields=t.isTupleTy) {
            auto v=cast(VectorTy)t;
            if(!v && !fields.length) return ".unit";
            auto start=suffixStart(fields);
            auto result=text("(.vector ",parameterType(v?v.next:fields[start])," ",fields.length-start,")");
            foreach_reverse(i;0..start) result="(.pair " ~ parameterType(fields[i]) ~ " " ~ result ~ ")";
            return result;
        }
        throw unsupported(t);
    }

    string carrier(Expression t) {
        if(recordOf(t)) return recordCarrier(t);
        t=shape(t);
        if(auto id=cast(Identifier)t) if(auto name=lookup(id.meaning,typeBinders)) return name;
        if(cast(UnionTy)t || cast(ArrayTy)t || cast(VectorTy)t && !t.isTupleTy) return unionCarrier(t);
        if(t is unit) return "Unit";
        if(cast(TypeTy)t) return "Binding.Ty";
        if(cast(BottomTy)t) return "Empty";
        if(auto arrow=cast(FunTy)t)
            return paren((checked?"CheckedClosure ":"Closure ") ~ carrier(arrow.dom) ~ " " ~ carrier(arrow.cod));
        if(auto fields=t.isTupleTy) {
            auto a=cast(VectorTy)t;
            if(!fields.length && !a) return "Unit";
            auto j=suffixStart(fields);
            auto ty=text("(Fields ",fields.length-j," ",carrier(a?a.next:fields[j]),")");
            foreach_reverse(i;0..j) ty=paren(carrier(fields[i]) ~ " × " ~ ty);
            return ty;
        }
        if(auto app=cast(CallExp)t) {
            import ast.semantic_ : isPreludeSymbol;
            if(app.isSquare && isPreludeSymbol(cast(Identifier)app.e)=="Distribution")
                return (checked?"(Law ":"(Distribution.D ") ~ carrier(app.arg) ~ ")";
        }
        switch(isNumericTy(t)) {
            case NumericType.Bool: return "Bool";
            case NumericType.ℕt: return "ℕ";
            case NumericType.ℤt: return "ℤ";
            case NumericType.ℚt: return "ℚ";
            case NumericType.ℝ: return "ℝ";
            default: throw unsupported(t);
        }
    }
    // Track literal declaration values by lexical identity. A branch's
    // local dimension can already be known while its merged value is not.
    LiteralExp[Declaration] dimensions;

    // A known array length chooses the bounded iteration semantics.
    // Keep these facts separate from dimensions. An opened row is
    // still a row, even if its length witness is known statically.
    size_t[Declaration] rowWidths;
    size_t[Declaration] constructorLengths;
    size_t shortWidth(Expression e) {
        import std.conv : to;
        auto x=withoutIdentityAnnotations(e);
        if(auto t=cast(TypeAnnotationExp)x) x=t.e;
        if(auto id=cast(Identifier)x) return rowWidths.get(id.meaning,size_t.max);
        if(auto v=cast(VectorExp)x) return v.e.length;
        if(auto cat=cast(CatExp)x) {
            auto l=shortWidth(cat.e1),r=shortWidth(cat.e2);
            return l<=loopUnrollThreshold && r<=loopUnrollThreshold ? l+r : size_t.max;
        }
        if(auto c=cast(CallExp)x) {
            auto n=c.arg;
            if(!zeroArray(c)) {
                auto f=c.e;
                if(auto inst=cast(CallExp)f) if(inst.isSquare) f=inst.e;
                auto args=cast(TupleExp)n;
                if(!arrayFamily(f) || !args || args.e.length!=2) return size_t.max;
                n=args.e[0];
            }
            auto width=n.asIntegerConstant(true);
            // A captured constructor dimension participates in the same
            // finite-range decision as its literal initializer.
            if(!width) if(auto dim=knownWidth(n)) width=dim.asIntegerConstant();
            if(width && width.get()>=0 && width.get()<=loopUnrollThreshold) return width.get().to!size_t;
        }
        return size_t.max;
    }
    // A vector stored as a row still uses finite stages when carried by
    // a range. An opened array has the same carrier but uses a kernel.
    enum Storage { ordinary, array, compactVector }
    Storage[Declaration] openedArrays;
    Storage storage(Declaration d) {
        for(; d; d=d.splitFrom) if(auto kind=d in openedArrays) return *kind;
        return Storage.ordinary;
    }
    bool openedArray(Declaration d) { return storage(d)!=Storage.ordinary; }
    bool aliasesRow(Expression e, Expression wanted=null) {
        auto id=cast(Identifier)withoutIdentityAnnotations(e);
        if(!id) return false;
        if(openedArray(id.meaning)) return true;
        return (wanted?wanted:e.type).isTupleTy && rowElement(shape(id.type));
    }
    // A specialized parameter stays known when passed as a witness to a
    // nested call. Only the carrier is specialized. The witness expression
    // itself still runs in its original position before the arguments.
    LiteralExp knownWidth(Expression e) {
        if(auto k=e.asIntegerConstant())
            if(k.get()>=0 && k.get()<=size_t.max) return LiteralExp.makeInteger(k.get());
        if(auto id=cast(Identifier)e)
            for(auto d=id.meaning;d;d=d.splitFrom)
                if(auto n=d in dimensions) return *n;
        return null;
    }
    // A checked refinement can expose a fixed length without rebuilding
    // the array. Its indices still read and update the original row.
    Expression shape(Expression t,Declaration decl=null) {
        if(auto v=cast(VectorTy)t) if(openedArray(decl)) return arrayTy(v.next);
        if(auto v=cast(VectorTy)t) if(!v.isTupleTy) {
            if(auto n=knownWidth(v.num)) return vectorTy(v.next,n);
        }
        return t;
    }
    Expression rowElement(Expression t) {
        t=shape(t);
        if(auto a=cast(ArrayTy)t) return a.next;
        if(auto v=cast(VectorTy)t) if(!v.isTupleTy) return v.next;
        return null;
    }
    string castValue(string v, Expression from, Expression to) {
        from=shape(from);
        to=shape(to);
        if(auto source=cast(VectorTy)from) if(source.isTupleTy)
            if(auto target=rowElement(to)) {
                unions=true;
                // A reaching prefix may stop before a widened row is used.
                // An empty source then leaves the target type unconstrained.
                auto arg=replay.plan.loops.length && cast(BottomTy)source.next
                    ? "(β := " ~ carrier(target) ~ ") " : "";
                return "vectorRow " ~ arg ~ paren(v) ~ " (fun entry => " ~ widenValue("entry",source.next,target) ~ ")";
            }
        if(auto source=rowElement(from)) if(auto target=rowElement(to))
            if(isEqual(source,target,null)) return v;
        if (from is to || isEqual(from,to,null)) return v;
        if(cast(BottomTy)from) return "fromEmpty " ~ paren(v);
        if(checked) {
            import ast.semantic_ : isPreludeSymbol;
            auto a=cast(CallExp)from, b=cast(CallExp)to;
            if(a && b && a.isSquare && b.isSquare &&
               isPreludeSymbol(cast(Identifier)a.e)=="Distribution" &&
               isPreludeSymbol(cast(Identifier)b.e)=="Distribution")
                return "mapLaw " ~ paren(v) ~ " (fun x => " ~ widenValue("x",a.arg,b.arg) ~ ")";
        }
        if(auto a=cast(FunTy)from) if(auto b=cast(FunTy)to) {
            auto arg=fresh(), result=fresh();
            auto input=widenValue("some " ~ arg,b.dom,a.dom);
            auto call="applyClosure " ~ paren(v) ~ " " ~ paren(input);
            auto output=point(widenValue("some " ~ result,a.cod,b.cod));
            return "closure fun " ~ paren(arg ~ " : " ~ carrier(b.dom)) ~ " =>\n  " ~
                indent(sequence(call,result,output,b.cod));
        }
        // A tuple has no single element type. Widen its components
        // individually, after evaluating the tuple as a single value.
        if(auto target=rowElement(to)) if(auto inputs=from.isTupleTy) {
            tupleRows=unions=true;
            string[] values;
            foreach(i;0..inputs.length) {
                visit();
                values~=widenValue(projection(inputs,v,i),inputs[i],target);
            }
            return "tupleRow [" ~ values.join(", ") ~ "]";
        }
        // An opened array keeps its row representation when a loop or
        // branch widens its elements. Only the element conversion changes.
        if(auto target=rowElement(to)) {
            auto source=rowElement(from);
            if(!source) throw unsupported(from);
            unions=true;
            return "mapRow " ~ paren(v) ~ " (fun entry => " ~ widenValue("entry",source,target) ~ ")";
        }
        auto fields=from.isTupleTy, targets=to.isTupleTy;
        if(fields && targets && fields.length==targets.length && fields.length) {
            string[] values;
            foreach(i;0..fields.length) {
                visit();
                values~=widenValue(projection(fields,v,i),fields[i],targets[i]);
            }
            return product(targets,values);
        }
        auto i=isNumericTy(from), j=isNumericTy(to);
        if(!i || j<i || j>NumericType.ℝ) throw unsupported(to);
        if(i==NumericType.Bool) {
            v=v=="some true"?"some (1 : ℕ)":v=="some false"?"some (0 : ℕ)":"bit " ~ paren(v);
            i=NumericType.ℕt;
        }
        if(i==NumericType.ℕt && j==NumericType.ℝ) return "realOfNat " ~ paren(v);
        foreach(k;cast(int)i..cast(int)j)
            v=["","","toInt ","toRat ","toReal "][k] ~ paren(v);
        return v;
    }
    Declaration binding(Declaration d, Locals env) {
        for(auto it=d; it; it=it.splitFrom) if(it in env) return it;
        // A read-only capture can leave a loop or branch under a fresh
        // declaration. Follow the merge only when the checker established
        // that every incoming path denotes the same value.
        if(d && d.canonicalSource in env) return d.canonicalSource;
        return null;
    }
    // The payload of a bound scalar is present. Keep each total
    // widening in the term, including the floor of a range position.
    // Leave general partial expressions under their strict assignment.
    private string promotedLocation(Expression e,Locals env) {
        auto id=cast(Identifier)e;
        if(!id) return null;
        auto key=binding(id.meaning,env);
        if(!key || key in localRows) return null;
        string how;
        switch(isNumericTy(e.type)) {
            case NumericType.ℕt:
                how="natural";
                for(auto d=key;d;d=d.splitFrom) if(auto read=d in rowIndices) {
                    *read=true;
                    how="position";
                    break;
                }
                break;
            case NumericType.ℤt: how="integer"; break;
            case NumericType.ℚt: how="rational"; break;
            default: return null;
        }
        return "LocationValue." ~ how ~ " " ~ paren(env[key]);
    }

    // A counter alias still denotes the signed position until it is
    // consumed, including when a join reads it to widen a field.
    private string boundScalar(Declaration key,string name) {
        for(auto d=key;d;d=d.splitFrom)
            if(auto read=d in rowIndices) {
                *read=true;
                return "naturalPosition (some " ~ name ~ ")";
            }
        return "some " ~ name;
    }
    string lookup(Declaration d, Locals env) {
        auto key=binding(d,env);
        return key ? env[key] : null;
    }

    // Sequencing an explicit return is strict assignment. In particular,
    // a partial scalar such as the error probability of an earlier law
    // must be evaluated even if the continuation ignores it.
    private string[string] returnedValues;

    string point(string v) {
        auto p=(checked?"ok ":"ret ") ~ paren(v);
        returnedValues[p]=v;
        return p;
    }

    string sequence(string source, string binder, string rest, Expression resultType) {
        if(auto v=source in returnedValues)
            return "assign " ~ paren(*v) ~ " fun " ~ binder ~ " =>\n" ~ rest;
        auto op=checked?"sampleChecked":resultType is ℝ()?"sampleReal":"sample";
        return op ~ " " ~ paren(source) ~ " fun " ~ binder ~ " =>\n" ~ rest;
    }

    // Convert the parsed mantissa, radix and exponent directly. No decimal
    // approximation or source token is spliced into a Lean expression.
    string numeral(LiteralExp n) {
        import std.bigint : BigInt;
        if(auto k=n.asIntegerConstant()) {
            // qsym represents integers outside the pattern payload as
            // exact arithmetic on shorter decimal chunks.
            if(k.get()>long.max || k.get()<long.min) wideInteger=true;
            return text(k.get());
        }
        if(auto q=n.asRationalConstant()) {
            auto parts=q.get(), exponent=parts[3];
            if(exponent < -4096 || exponent > 4096) throw unsupported(n);
            auto a=parts[0], b=parts[1];
            auto power=BigInt(parts[2])^^(exponent<0?-exponent:exponent);
            if(exponent<0) b*=power; else a*=power;
            return text("(",a," / ",b,")");
        }
        return null;
    }

    // Only the literal case carries a static proof of the prelude bounds.
    bool literalCoin(Expression e) {
        if (auto a=cast(TypeAnnotationExp)e) return isSubtype(a.e.type,a.type) && literalCoin(a.e);
        if (auto d=cast(DivExp)e) {
            if (!cast(LiteralExp)d.e1 || !cast(LiteralExp)d.e2) return false;
            auto n=d.e1.asIntegerConstant(), den=d.e2.asIntegerConstant();
            return n && den && den.get()>0 && n.get()>=0 && n.get()<=den.get();
        }
        if (auto l=cast(LiteralExp)e) if (auto n=l.asIntegerConstant()) return n.get()==0 || n.get()==1;
        return false;
    }

    // Match the literal kernels of primitiveLaw. Variance and Laplace
    // scale may be zero, whereas an exponential rate must be positive.
    bool literalScale(Expression e,bool strict=false) {
        if(auto a=cast(TypeAnnotationExp)e) return isSubtype(a.e.type,a.type) && literalScale(a.e,strict);
        if(auto d=cast(DivExp)e) return literalScale(d.e1,strict) && cast(LiteralExp)d.e2 && isPositive(d.e2);
        if(auto l=cast(LiteralExp)e) {
            auto least=strict?1:0;
            if(auto n=l.asIntegerConstant()) return n.get()>=least;
            if(auto q=l.asRationalConstant()) return q.get()[0]>=least && q.get()[1]>0;
        }
        return false;
    }

    string constant(Expression e) {
        if(auto a=cast(TypeAnnotationExp)e) {
            if(!isNumericTy(a.e.type) || isNumericTy(a.type)<isNumericTy(a.e.type)) throw unsupported(a);
            return constant(a.e);
        }
        if(auto n=cast(LiteralExp)e) if(auto k=numeral(n)) return k;
        if(auto u=cast(UMinusExp)e) return "(-" ~ constant(u.e) ~ ")";
        if(auto q=cast(DivExp)e) {
            auto d=cast(LiteralExp)q.e2;
            if(!d || !d.asIntegerConstant() || d.asIntegerConstant().get()<=0) throw unsupported(q);
            return paren(constant(q.e1) ~ " / " ~ constant(d));
        }
        throw unsupported(e);
    }
    // Nullary PSI definitions use Unit as their explicit domain when
    // passed as values. A literal lambda closes over the current locals.
    // Function values must retain the prelude's argument checks. A literal
    // call may discharge those checks directly at its call site.
    string preludeOperation(string name) {
        if(name=="flip" || name=="bernoulli") return checked?"checkedFlip":"uncheckedFlip";
        if(!checked) return null;
        switch(name) {
            case "log": return "checkedLog";
            case "geometric": return "geometric";
            case "expectation": return "expectationLaw";
            case "gauss": continuous=true; return "checkedGauss";
            case "laplace": continuous=true; return "checkedLaplace";
            case "uniform": continuous=true; return "checkedUniform";
            case "exponential": continuous=true; return "checkedExponential";
            default: return null;
        }
    }

    // The two fields of array[α](length, initial) share a vector when
    // α is ℕ, but use a pair otherwise. Keep the primitive curried until
    // the call has selected the concrete argument layout.
    bool[Declaration] arrayFamilies;
    bool arrayFamily(Expression e) {
        import ast.semantic_ : isPreludeSymbol;
        auto id=cast(Identifier)forwarded(e);
        return id && (isPreludeSymbol(id)=="array" || id.meaning in arrayFamilies);
    }

    string arrayClosure(CallExp inst, Locals env) {
        if(!checked || !inst.isSquare || !arrayFamily(inst.e)) return null;
        auto params=cast(FunTy)inst.type;
        if(!params || !cast(ArrayTy)params.cod) return null;
        auto fields=params.dom.isTupleTy;
        if(!fields || fields.length!=2) throw unsupported(inst);
        unions=true;
        auto op="checkedArray";
        if(auto id=cast(Identifier)forwarded(inst.e))
            if(auto bound=lookup(id.meaning,env)) op=bound ~ " " ~ carrier(fields[1]);
        return "fun (pair : " ~ carrier(params.dom) ~ ") => " ~ op ~ " " ~
            paren(projection(fields,"some pair",0)) ~ " " ~ paren(projection(fields,"some pair",1));
    }

    // Share the same restrictions on type families used as values and
    // at immediate calls. The outer abstraction returns just a lambda.
    LambdaExp instanceBody(FunctionDef outer) {
        if(!outer || !outer.isSquare || !outer.body_ || outer.body_.s.length!=1 ||
           outer.capturedDecls.length || outer.context) return null;
        auto ret=cast(ReturnExp)outer.body_.s[0];
        auto lambda=ret?cast(LambdaExp)ret.e:null;
        if(!lambda || !lambda.fd || !lambda.fd.body_ || lambda.fd.isSquare) return null;
        return lambda;
    }

    string functionValue(Expression e, Locals env) {
        if(auto inst=cast(CallExp)e) if(inst.isSquare) {
            if(auto body=arrayClosure(inst,env)) return body;
            // A concrete type application can be passed on as a closure
            // without calling the resulting function here.
            auto id=cast(Identifier)inst.e;
            if(!id || !id.meaning || lookup(id.meaning,env)) return null;
            auto outer=cast(FunctionDef)id.meaning.canonicalSource;
            auto lambda=instanceBody(outer);
            if(!lambda) return null;
            auto tuple=cast(TupleExp)inst.arg;
            auto args=outer.isTuple && tuple ? tuple.e : [inst.arg];
            auto saved=typeBinders;
            typeBinders=saved.dup;
            scope(exit) typeBinders=saved;
            if(!bindConcreteTypes(outer,args)) return null;
            foreach(d;lambda.fd.capturedDecls) if(!lookup(d,typeBinders)) throw unsupported(inst);
            return functionValue(lambda,null);
        }
        FunctionDef fd;
        string body;
        if(auto lambda=cast(LambdaExp)e) {
            fd=lambda.fd;
            if(fd in functions) throw unsupported(e);
            scope(exit) functions.remove(fd);
            body=functionBody(fd,env,true);
        } else if(auto id=cast(Identifier)e) {
            if(!id.meaning || lookup(id.meaning,env)) return null;
            fd=cast(FunctionDef)id.meaning.canonicalSource;
            if(!fd || !fd.body_ || fd.isSquare && !valueFamily(fd)) return null;
            import ast.semantic_ : isPreludeSymbol;
            if(auto op=preludeOperation(isPreludeSymbol(id)))
                return "fun (arg : " ~ carrier(fd.ftype.dom) ~ ") => " ~ op ~ " (some arg)";
            body=functionName(fd,e);
        } else return null;
        return fd.params.length?body:"fun (_ : Unit) =>\n  " ~ indent(body);
    }

    string atomic(Expression e, Locals env) {
        if(auto v=e in evaluatedOperands) return *v;
        if(current && current.isConstructor && isReceiver(e,current.thisVar)) return initialized(env);
        if(auto o=cast(OpenExp)e) if(o.scalar && o.witnesses.length==1)
            if(auto v=lookup(o.witnesses[0],env)) return "some " ~ v;
        if(cast(FunTy)e.type) if(auto f=functionValue(e,env))
            return paren("closure " ~ paren(f) ~ " : Option " ~ carrier(e.type));
        if(auto h=cast(PlaceholderExp)e) {
            auto name=local(h.ident.name,"hole");
            holes[h.ident.name]=name;
            return "some " ~ name;
        }
        if (auto id=cast(Identifier)e) {
            if(auto key=binding(id.meaning,env)) {
                auto name=env[key];
                // A local value family uses a pair when applied. When
                // returned as data, expose its two lexical arguments.
                if(auto state=key in localRows) {
                    auto args=product((*state).isTupleTy,["some n","some xs"]);
                    auto run="assign " ~ paren(args) ~ " " ~ name;
                    return "closure (fun n => " ~ point("closure (fun xs => " ~ run ~ ")") ~ ")";
                }
                return boundScalar(key,name);
            }
            if(isBuiltIn(id)==BuiltIn.π) return "some Functions.pi";
            // Only an initializer made available by the checker may be
            // read outside the local environment. Preserve global names.
            if(auto init=id.getInitializer()) {
                if(auto existing=id.meaning in globals) return *existing;
                visit();
                auto v=atomic(init,null);
                if(!v) v=value(init,null);
                if(!v) return null;
                auto name=local(id.name,"global");
                globals[id.meaning]=name;
                helpers~=name ~ " : Option " ~ carrier(id.type) ~
                    " := " ~ castValue(v,init.type,id.type) ~ "\n\n";
                return name;
            }
            throw unsupported(e);
        }
        if (auto n=cast(LiteralExp)e) if(auto k=numeral(n)) {
            if(e.type is Bool()) {
                if(auto i=n.asIntegerConstant()) return i.get()==0?"some false":"some true";
                return n.asNaturalScientificValue()==1?"some true":"some false";
            }
            return "some (" ~ k ~ " : " ~ carrier(e.type) ~ ")";
        }
        if(auto t=cast(TupleExp)e) if(!t.e.length) return "some ()";
        return null;
    }
    // Do not introduce a draw for a pure partial operation. In particular a
    // test on an earlier continuous draw is a strict let, not a new measure.
    string complement(UBitNotExp u, string v) {
        if(u.type !is ℤt()) throw unsupported(u);
        bitwise=true;
        return "complementZ " ~ paren(castValue(v,u.e.type,ℤt()));
    }
    string negative(UMinusExp u, string v) {
        auto op=u.type is ℤt()?"negZ":u.type is ℚt()?"negQ":u.type is ℝ()?"negR":null;
        if(!op) throw unsupported(u);
        return op ~ " " ~ paren(castValue(v,u.e.type,u.type));
    }
    // At a declared type boundary, a Boolean widens to the indicator in
    // that carrier. Arithmetic operators have their own promotion rules.
    string widenValue(string v,Expression from,Expression to) {
        if(from is Bool()) {
            if(to is ℝ()) return "bitReal " ~ paren(v);
            if(to is ℤt() || to is ℚt()) return "Value.mask " ~ paren(v) ~ " (some (1 : " ~ carrier(to) ~ "))";
        }
        return castValue(v,from,to);
    }

    // A statically in-bounds index into an already evaluated product
    // projects a value. Only the receiver, if effectful, needs a draw.
    size_t fieldIndex(IndexExp i) {
        import std.conv : to;
        auto fields=aliasesRow(i.e)?null:shape(i.e.type).isTupleTy;
        if(!fields || !cast(LiteralExp)i.a) return size_t.max;
        auto k=i.a.asIntegerConstant();
        if(!k || k.get()<0 || k.get()>=fields.length) return size_t.max;
        return k.get().to!size_t;
    }
    // The checker's one-argument array is a primitive zero-filled
    // row. The two-argument prelude performs its own length check.
    bool zeroArray(CallExp c) {
        auto id=cast(Identifier)c.e;
        return id && !id.meaning && id.name=="array" && !c.isSquare &&
            isSubtype(c.arg.type,ℕt()) && c.type==arrayTy(ℝ());
    }
    string zeroRow(string n) {
        unions=true;
        return "repeatRow " ~ paren(n) ~ " (some (literalReal 0))";
    }
    string csvInput(CallExp c) {
        import qsymdata : csvCells;
        import std.algorithm : any;
        unions=true;
        auto matrix=c.type==arrayTy(arrayTy(ℝ()));
        string[] rows;
        foreach(cells;csvCells(c,matrix)) {
            foreach(_;cells) visit();
            rows~="[" ~ cells.join(", ") ~ "]";
        }
        auto path=c.arg.asStringConstant().get();
        if(path.any!(ch=>ch<' ')) throw unsupported(c);
        auto label="\"" ~ path.replace("\\","\\\\").replace("\"","\\\"") ~ "\" ";
        return matrix?"readCSVMatrix " ~ label ~ "[" ~ rows.join(", ") ~ "]":"readCSV " ~ label ~ rows[0];
    }

    string value(Expression e,Locals env) {
        if(auto f=cast(FieldExp)e) if(auto v=memberValue(f,env)) return v;
        // A row of values is constructed directly. A computed component
        // must first execute its potentially effectful program.
        if(auto a=cast(TypeAnnotationExp)e) if(auto row=cast(ArrayTy)a.type)
            if(auto v=cast(VectorExp)a.e) {
                string[] items;
                foreach(item;v.e) {
                    auto x=atomic(item,env);
                    if(!x) return null;
                    items~=widenValue(x,item.type,row.next);
                }
                unions=true;
                return paren("rowLiteral [" ~ items.join(", ") ~ "] : Option " ~ carrier(a.type));
            }
        if(auto s=cast(SliceExp)e) if(auto fixed=e.type.isTupleTy) {
            import std.conv : to;
            auto fields=shape(s.e.type).isTupleTy;
            auto lo=s.l.asIntegerConstant(true), hi=s.r.asIntegerConstant(true);
            if(fields && fixed.length && !aliasesRow(s.e) && lo && hi && lo.get()>=0 &&
               hi.get()<=fields.length && hi.get()-lo.get()==fixed.length && atomic(s.l,env) && atomic(s.r,env))
                if(auto xs=atomic(s.e,env)) return part(fields,xs,lo.get().to!size_t,fixed);
        }
        if(auto f=cast(FieldExp)e) if(f.f.name=="length" && !f.f.meaning && rowElement(f.e.type))
            if(auto v=atomic(f.e,env)) {
                unions=true;
                return "rowLength " ~ paren(v);
            }
        if(auto a=cast(TypeAnnotationExp)e) if(rowElement(a.type) && rowElement(a.e.type)) {
            if(auto v=atomic(a.e,env)) return castValue(v,a.e.type,a.type);
            // An identity annotation on a pure row must preserve that value.
            // A second draw here would test the success marker a second time.
            if(checked && withoutIdentityAnnotations(a) !is a) return value(a.e,env);
        }
        if(auto i=cast(IndexExp)e) {
            // A half-open traversal reads the same row whose length bounded
            // the counter. A new declaration after a write does not match.
            // This is a partial scalar lookup, so bind it as a value.
            if(!checked && rowElement(i.e.type))
                if(auto xs=cast(Identifier)i.e) if(auto pos=cast(Identifier)i.a)
                    if(xs.meaning && rowBounds.get(pos.meaning,null) is xs.meaning && pos.type is ℕt()) {
                        unions=true;
                        return "lookupRow " ~ paren(atomic(xs,env)) ~ " " ~ paren(atomic(pos,env));
                    }
            auto j=fieldIndex(i);
            if(j!=size_t.max) if(auto v=atomic(i.e,env)) {
                auto fields=shape(i.e.type).isTupleTy;
                return widenValue(projection(fields,v,j),fields[j],i.type);
            }
        }
        if(auto c=cast(CallExp)e) {
            if(isBuiltInCall(c)==BuiltIn.readCSV) return csvInput(c);
            if(zeroArray(c)) if(auto n=atomic(c.arg,env))
                return zeroRow(castValue(n,c.arg.type,ℕt()));
            if(isBuiltInCall(c)==BuiltIn.sampleFrom) return literalKernel(c,env,c.type,true);
            if(auto summary=visitSummary(c)) {
                if(checked && isBuiltInCall(c)==BuiltIn.Expectation) return null;
                if(atomic(c.arg,env)) return summary;
            } else if(!checked && !env.length && isBuiltInCall(c)==BuiltIn.Marginal && atomic(c.arg,env))
                return "normalizedLaw " ~ paren(program(c.arg,env,c.arg.type));
        }
        auto vector=cast(VectorExp)e;
        auto tuple=cast(TupleExp)e;
        if(vector || tuple) if(auto t=e.type.isTupleTy) {
            auto fields=vector?vector.e:tuple.e;
            if(fields.length!=t.length || !fields.length && !vector) return null;
            string[] items;
            foreach(i,x;fields) {
                auto v=atomic(x,env);
                if(!v) return null;
                items~=widenValue(v,x.type,t[i]);
            }
            return product(t,items);
        }
        // Widening an atomic value evaluates no further computation.
        // A narrowing annotation still needs its checked cast.
        if(auto a=cast(TypeAnnotationExp)e)
            if(isNumericTy(a.e.type) && isNumericTy(a.e.type)<=isNumericTy(a.type))
                if(auto v=atomic(a.e,env)) return widenValue(v,a.e.type,a.type);
        if(auto u=cast(UPlusExp)e) return atomic(u.e,env);
        if(auto u=cast(UMinusExp)e) if(auto v=atomic(u.e,env)) return negative(u,v);
        if(auto u=cast(UBitNotExp)e) if(auto v=atomic(u.e,env)) return complement(u,v);
        if(auto b=cast(ABinaryExp)e) {
            if(cast(AndThenExp)e || cast(OrElseExp)e) return null;
            if(cast(NSubExp)e || (cast(DivExp)e || cast(IDivExp)e || cast(ModExp)e) && !isNonzero(b.e2,true)) return null;
            if(cast(PowExp)e && isNumericTy(b.e2.type)>NumericType.ℕt && !isPositive(b.e1,true)) return null;
            auto x=atomic(b.e1,env), y=atomic(b.e2,env);
            if(x && y) return binary(b,x,y);
        }
        if(auto u=cast(UNotExp)e) if(auto v=atomic(u.e,env)) return "Value.not " ~ paren(v);
        return null;
    }
    // Evaluate the argument before sampling the returned row. Even if
    // this call has a fixed length, a row consumer can use it directly.
    string readProducer(Expression e, Locals env, Expression answer, Then next, Expression target=null) {
        auto fd=rowProducer(e);
        auto element=rowElement(target?target:e.type);
        if(!fd || !element || !isEqual(element,rowElement(fd.ret),null)) return null;
        auto c=cast(CallExp)e;
        auto callee=functionName(fd,c);
        return argument(c.arg,fd.ftype.dom,env,answer,(v){
            auto row=fresh();
            return sequence("assign " ~ paren(v) ~ " " ~ callee,row,next("some " ~ row),answer);
        });
    }

    string read(Expression e, Locals env, Expression answer, Then next) {
        if(auto v=atomic(e,env)) return next(v);
        if(auto o=cast(OpenExp)e) return openValue(o,env,answer,next);
        if(auto call=readProducer(e,env,answer,next)) return call;
        auto x=fresh();
        if(auto v=value(e,env))
            return "assign " ~ paren(v) ~ " fun " ~ x ~ " =>\n" ~ next("some " ~ x);
        auto term=program(e,env,e.type,true);
        return sequence(term,x,next("some " ~ x),answer);
    }

    string literal(Expression e, Expression[] items, Locals env) {
        auto fields=e.type.isTupleTy;
        if(!fields || fields.length!=items.length) throw unsupported(e);
        string[] values;
        string collect(size_t i) {
            if(i==items.length) return point(product(fields,values));
            visit();
            return read(items[i],env,e.type,(v){
                values~=widenValue(v,items[i].type,fields[i]);
                return collect(i+1);
            });
        }
        return collect(0);
    }

    // Subtraction negates in the right operand's signed type before
    // promotion. This applies equally to x - floor(x / y) * y.
    private string widenedDifference(string left,string y,Expression signed,Expression t) {
        auto neg=signed is ℤt()?"negZ ":"negQ ";
        auto term=neg ~ paren(y);
        return (t is ℝ()?"addR ":"addQ ") ~ left ~ " " ~ paren(castValue(term,signed,t));
    }

    string binary(ABinaryExp b,string x,string y) {
        if(cast(CatExp)b) {
            // Both operands have been evaluated by read. A syntactically
            // empty side contributes no entries. Preserve the other carrier
            // (including its lookup outside the domain), widening as usual.
            // Never strip a checked coercion or elide an operand's effects.
            bool emptyOperand(Expression e) {
                if(e.type is unit) return true;
                while(auto a=cast(TypeAnnotationExp)e) {
                    if(a.annotationType!=TypeAnnotationType.annotation) return false;
                    e=a.e;
                }
                auto v=cast(VectorExp)e;
                return v && !v.e.length;
            }
            if(emptyOperand(b.e1)) return widenValue(y,b.e2.type,b.type);
            if(emptyOperand(b.e2)) return widenValue(x,b.e1.type,b.type);
            if(auto element=rowElement(b.type)) {
                unions=true;
                string convert(Expression e,string v) {
                    if(auto src=rowElement(e.type)) {
                        auto castEntry=widenValue("entry",src,element);
                        return "mapRow " ~ paren(v) ~ " (fun entry => " ~ castEntry ~ ")";
                    }
                    return widenValue(v,e.type,b.type);
                }
                return "concatRows " ~ paren(convert(b.e1,x)) ~ " " ~ paren(convert(b.e2,y));
            }
            auto left=b.e1.type.isTupleTy, right=b.e2.type.isTupleTy, outFields=b.type.isTupleTy;
            if(!left || !right || !outFields || !outFields.length ||
               outFields.length!=left.length+right.length) throw unsupported(b);
            string[] items;
            void append(ITupleTy fields,string value) {
                foreach(i;0..fields.length) {
                    visit();
                    items~=widenValue(projection(fields,value,i),fields[i],outFields[items.length]);
                }
            }
            append(left,x);
            append(right,y);
            return product(outFields,items);
        }
        bool bits=b.e1.type is Bool() && b.e2.type is Bool();
        if(cast(AndExp)b || bits && cast(BitAndExp)b) return "Value.and " ~ paren(x) ~ " " ~ paren(y);
        if(cast(OrExp)b || bits && cast(BitOrExp)b) return "Value.or " ~ paren(x) ~ " " ~ paren(y);
        if(cast(XorExp)b || bits && cast(BitXorExp)b)
            return "Value.not (Functions.eqB.apply " ~ paren(x) ~ " " ~ paren(y) ~ ")";
        if(cast(BitAndExp)b || cast(BitOrExp)b || cast(BitXorExp)b) {
            bitwise=true;
            auto op=cast(BitAndExp)b?"bitAndZ ":cast(BitOrExp)b?"bitOrZ ":"bitXorZ ";
            auto value=op ~ paren(castValue(x,b.e1.type,ℤt())) ~ " " ~ paren(castValue(y,b.e2.type,ℤt()));
            if(b.type is ℤt()) return value;
            if(b.type is ℕt()) return "Functions.floorN.apply (toReal (toRat " ~ paren(value) ~ "))";
            if(b.type is Bool()) return "nonzeroZ " ~ paren(value);
            throw unsupported(b);
        }
        if(b.e1.type is Bool() && b.e2.type is Bool() && (cast(EqExp)b || cast(NeqExp)b)) {
            auto eq="Functions.eqB.apply " ~ paren(x) ~ " " ~ paren(y);
            return cast(EqExp)b?eq:"Value.not " ~ paren(eq);
        }
        auto cmp=cast(LtExp)b || cast(LeExp)b || cast(GtExp)b || cast(GeExp)b;
        if(cast(MulExp)b && b.type is Bool()) return "mulB " ~ paren(x) ~ " " ~ paren(y);
        if(cast(PowExp)b && b.type is Bool())
            return "nonzeroZ (toInt (Functions.powNN.apply " ~ paren(castValue(x,b.e1.type,ℕt())) ~
                " " ~ paren(castValue(y,b.e2.type,ℕt())) ~ "))";
        bool equal=cast(EqExp)b || cast(NeqExp)b;
        if((cmp || equal) && (cast(UnionTy)b.e1.type || cast(UnionTy)b.e2.type ||
            cast(ArrayTy)b.e1.type || cast(VectorTy)b.e1.type || cast(TupleTy)b.e1.type))
            return productComparison(b,x,y);
        auto t=b.type;
        if(cmp || equal) {
            t=isNumericTy(b.e1.type)>isNumericTy(b.e2.type)?b.e1.type:b.e2.type;
            if(t is Bool()) t=ℕt();
            if(equal && t is ℕt()) t=ℤt();
        }
        if(cast(ModExp)b && (t is ℤt() || t is ℕt())) {
            auto op=t is ℕt()?"modN ":"modZ ";
            return op ~ paren(castValue(x,b.e1.type,ℤt())) ~ " " ~ paren(castValue(y,b.e2.type,ℤt()));
        }
        if(cast(IDivExp)b && t is ℕt() && isSubtype(b.e1.type,ℕt()) && isSubtype(b.e2.type,ℕt()))
            return "Functions.divN.apply " ~ paren(castValue(x,b.e1.type,ℕt())) ~ " " ~ paren(castValue(y,b.e2.type,ℕt()));
        if(cast(ModExp)b || cast(IDivExp)b || cast(DivExp)b && t is ℝ() && b.e2.type !is ℝ()) {
            // Form the reciprocal in the divisor's own field. Promotion
            // to the common field happens at the multiplication.
            auto inverseType=b.e2.type is ℝ() ? ℝ() : ℚt();
            auto domain=b.e1.type is ℝ() ? ℝ() : inverseType;
            auto inverse=(inverseType is ℝ()?"Value.inv ":"Functions.invQ.apply ")
                ~ paren(castValue(y,b.e2.type,inverseType));
            auto quotient=(domain is ℝ()?"mulR ":"mulQ ") ~ paren(castValue(x,b.e1.type,domain))
                ~ " " ~ paren(castValue(inverse,inverseType,domain));
            if(cast(DivExp)b) return quotient;
            auto floor=(t is ℕt()?"Functions.floorN.apply ":"Functions.floorR.apply ")
                ~ paren(castValue(quotient,domain,ℝ()));
            if(!cast(ModExp)b) return floor;
            // The floor rounds towards -∞ even for a negative divisor.
            // Multiply in the field of the divisor before lifting the product.
            auto productType=isNumericTy(b.e2.type)<=NumericType.ℤt ? ℤt() : b.e2.type;
            auto mul=productType is ℝ()?"mulR ":productType is ℚt()?"mulQ ":"mulZ ";
            auto product=mul ~ paren(castValue(floor,ℤt(),productType)) ~ " "
                ~ paren(castValue(y,b.e2.type,productType));
            auto dividend=paren(castValue(x,b.e1.type,t));
            if(isNumericTy(productType)<isNumericTy(t))
                return widenedDifference(dividend,product,productType,t);
            return (t is ℝ()?"subR ":"subQ ") ~ dividend ~ " " ~ paren(product);
        }
        if(!isNumericTy(t) || isNumericTy(t)<NumericType.ℕt || isNumericTy(t)>NumericType.ℝ)
            throw unsupported(b);
        auto left=paren(castValue(x,b.e1.type,t)), right=paren(castValue(y,b.e2.type,t));
        auto suffix=["","","N","Z","Q","R"][isNumericTy(t)];
        if(equal) {
            if(cast(NeqExp)b)
                return "nonzero" ~ suffix ~ " (sub" ~ suffix ~ " " ~ left ~ " " ~ right ~ ")";
            return "eq" ~ suffix ~ " " ~ left ~ " " ~ right;
        }
        if(cmp) {
            auto op=cast(LtExp)b || cast(GtExp)b?"lt":"le";
            auto f=t is ℝ()?"Value." ~ op:"Functions." ~ op ~ suffix ~ ".apply";
            if(cast(GtExp)b || cast(GeExp)b) return f ~ " " ~ right ~ " " ~ left;
            return f ~ " " ~ left ~ " " ~ right;
        }
        if(explicitKernel && cast(PowExp)b && t is ℕt() && isNumericTy(b.e2.type)<=NumericType.ℕt)
            return "powNN " ~ left ~ " " ~ paren(castValue(y,b.e2.type,ℕt()));
        if(cast(PowExp)b && isNumericTy(b.e2.type)<=NumericType.ℕt)
            return "Functions.pow" ~ suffix ~ "N.apply " ~ left ~ " " ~ paren(castValue(y,b.e2.type,ℕt()));
        if(cast(PowExp)b && b.e2.type is ℤt() && (t is ℚt() || t is ℝ())) {
            signedPower=true;
            return "Functions.pow" ~ suffix ~ "Z.apply " ~ left ~ " " ~ paren(y);
        }
        if(cast(PowExp)b && t is ℝ() && (b.e2.type is ℝ() || b.e2.type is ℚt()))
            return "Functions.powerR.apply " ~ left ~ " " ~ right;
        if(explicitKernel && (cast(AddExp)b || cast(MulExp)b) && t is ℕt())
            return (cast(AddExp)b?"addN ":"mulN ") ~ left ~ " " ~ right;
        if((cast(AddExp)b || cast(MulExp)b) && (t is ℕt() || t is ℝ()))
            return left ~ (cast(AddExp)b?" +":" *") ~ (t is ℕt()?"ₙ ":"ᵣ ") ~ right;
        if((cast(NSubExp)b || cast(SubExp)b) && t is ℕt())
            return "Functions.subN.apply " ~ left ~ " " ~ right;
        if(cast(SubExp)b) {
            auto signed=isNumericTy(b.e2.type)<=NumericType.ℤt ? ℤt() : b.e2.type;
            if(isNumericTy(signed)<isNumericTy(t))
                return widenedDifference(left,castValue(y,b.e2.type,signed),signed,t);
        }
        auto op=cast(AddExp)b?"add":cast(MulExp)b?"mul":cast(SubExp)b?"sub":cast(DivExp)b?"div":null;
        if(!op) throw unsupported(b);
        return op ~ suffix ~ " " ~ left ~ " " ~ right;
    }

    string typeParameter(string binder) {
        auto param=" (" ~ binder ~ " : Type)";
        if(checked) param~=" [SuccessKernel " ~ binder ~ "]";
        return param;
    }

    // A type abstraction is a Lean family, outside the value carrier
    // of a single PSI call. Choose its binding once, before any uses at
    // concrete argument types.
    string typeFunction(Expression e, Locals env) {
        import ast.semantic_ : isPreludeSymbol;
        e=forwarded(e);
        if(auto id=cast(Identifier)e) {
            if(auto v=lookup(id.meaning,env)) return v;
            if(checked) {
                // Local abstractions use the same carrier-dependent success
                // projection as named functions, including prelude values.
                auto family="fun" ~ typeParameter("α") ~ " => ";
                auto op=isPreludeSymbol(id);
                if(op=="array") { unions=true; return "fun (α : Type) [choice : RowChoice α] => @checkedArray α choice"; }
                if(op=="infer") return family ~ "inferFunction α";
                if(op=="sample") return family ~ "fun (d : Law α) => sampleLaw (some d)";
                if(op=="errorPr") return family ~ "fun (d : Law α) => ok (errorPr (some d))";
            }
        }
        auto lambda=cast(LambdaExp)e;
        auto outer=lambda?lambda.fd:cast(FunctionDef)e;
        if(auto id=cast(Identifier)e) if(id.meaning)
            outer=cast(FunctionDef)id.meaning.canonicalSource;
        if(!outer || !outer.isSquare || !outer.body_ || outer.body_.s.length!=1) throw unsupported(e);
        auto ret=cast(ReturnExp)outer.body_.s[0];
        auto inner=ret?cast(LambdaExp)ret.e:null;
        if(!inner || inner.fd.isSquare) throw unsupported(e);
        auto saved=typeBinders;
        typeBinders=saved.dup;
        scope(exit) typeBinders=saved;
        string args;
        foreach(p;outer.params) {
            if(!cast(TypeTy)p.vtype) throw unsupported(e);
            auto binder=local(p.getName);
            foreach(name;typeBinders) if(name==binder) {
                binder=local(p.getName,text("type",++serial));
                break;
            }
            typeBinders[p]=binder;
            if(p.name && p.name.meaning) typeBinders[p.name.meaning]=binder;
            args~=typeParameter(binder);
        }
        auto body=functionValue(inner,env);
        return args.length ? "fun" ~ args ~ " =>\n  " ~ indent(body) : body;
    }

    string bindTypeFunction(Expression e,Locals env,Expression answer,string name,string rest) {
        e=forwarded(e);
        if(auto choice=cast(IteExp)e) {
            string arm(CompoundExp block) {
                if(!block || block.s.length!=1) throw unsupported(e);
                return typeFunction(block.s[0],env);
            }
            return read(choice.cond,env,answer,(v)=>
                "selectFunction " ~ paren(v) ~ "\n  " ~ indent(paren(arm(choice.then))) ~
                "\n  " ~ indent(paren(arm(choice.othw))) ~ " fun " ~ name ~ " =>\n" ~ rest);
        }
        return "let " ~ name ~ " := " ~ typeFunction(e,env) ~ "\n" ~ rest;
    }

    // Higher-rank PSI arguments are families of Lean functions. Bind
    // each one at the call site, outside the ordinary argument and any
    // recursive approximation. A recursive call may reuse the binder,
    // but it may not change the family while keeping the same self.
    Locals[FunctionDef] callbackParameters;
    string callbackCall(CallExp c,Locals env,Expression resultType) {
        import qsymshape : typeCallback;
        if(c.isSquare) return null;
        auto id=cast(Identifier)c.e;
        auto fd=id && id.meaning ? cast(FunctionDef)id.meaning.canonicalSource : null;
        if(!fd || fd.isSquare || !fd.body_ || fd.context || fd.capturedDecls.length) return null;
        auto tuple=cast(TupleExp)c.arg;
        auto args=fd.isTuple && tuple ? tuple.e : [c.arg];
        if(args.length!=fd.params.length) return null;
        auto active=fd in callbackParameters;
        Locals bound;
        string prefix;
        Expression[] values,fields;
        foreach(i,p;fd.params) {
            if(!typeCallback(p.vtype)) {
                values~=args[i];
                fields~=p.vtype;
                continue;
            }
            if(active) {
                auto v=cast(Identifier)forwarded(args[i]);
                if(!v || lookup(v.meaning,env)!=(*active)[p]) throw unsupported(c);
                bound[p]=(*active)[p];
            } else {
                auto name=local(p.getName,text("family",++serial));
                prefix~="let " ~ name ~ " := " ~ typeFunction(args[i],env) ~ "\n";
                bound[p]=name;
            }
        }
        if(!bound.length || !values.length) return null;
        auto state=fields.length==1 ? fields[0] : tupleTy(fields);
        string fn;
        if(active) fn=functionName(fd,c);
        else {
            if(fd in functions) throw unsupported(c);
            callbackParameters[fd]=bound;
            scope(exit) { callbackParameters.remove(fd); functions.remove(fd); }
            fn=paren(functionBody(fd,bound,false,null,state));
        }
        string apply(size_t index,string[] xs) {
            if(index==values.length) {
                auto actual=xs.length==1 ? xs[0] : product(state.isTupleTy,xs);
                return "assign " ~ paren(actual) ~ " " ~ fn;
            }
            return argument(values[index],fields[index],env,resultType,
                (v)=>apply(index+1,xs~v));
        }
        return prefix ~ apply(0,null);
    }

    // Install the actual type arguments only for the lexical scope of
    // this instantiation. Never erase an effectful type computation.
    bool bindConcreteTypes(FunctionDef fd,Expression[] args) {
        if(args.length!=fd.params.length) return false;
        foreach(i,p;fd.params) {
            if(!cast(TypeTy)p.vtype) return false;
            auto t=staticTypeValue(args[i]);
            if(!t) return false;
            auto actual=carrier(unfoldTypeVariables(t));
            typeBinders[p]=actual;
            if(p.name && p.name.meaning) typeBinders[p.name.meaning]=actual;
        }
        return true;
    }

    // A square application may itself produce a value, with no following
    // call. Instantiate its type parameters lexically. A recursive back
    // edge at these same parameters denotes the same fixed point.
    bool[FunctionDef] typeInstances;
    string typeInstance(CallExp c) {
        if(!c.isSquare || cast(FunTy)c.type) return null;
        auto id=cast(Identifier)c.e;
        auto fd=id && id.meaning ? cast(FunctionDef)id.meaning.canonicalSource : null;
        if(!fd || !fd.isSquare || !fd.body_ || fd.capturedDecls.length || fd.context) return null;
        auto tuple=cast(TupleExp)c.arg;
        auto args=fd.isTuple && tuple ? tuple.e : [c.arg];
        if(!args.length || args.length!=fd.params.length) return null;
        foreach(p;fd.params) if(!cast(TypeTy)p.vtype) return null;
        if(fd in typeInstances) {
            foreach(i,p;fd.params) {
                auto arg=cast(Identifier)args[i];
                if(!arg || arg.meaning !is p && (!p.name || arg.meaning !is p.name.meaning))
                    throw unsupported(c);
            }
            return functionName(fd,c);
        }
        if(fd in functions) return null;
        auto saved=typeBinders;
        typeBinders=saved.dup;
        scope(exit) typeBinders=saved;
        if(!bindConcreteTypes(fd,args)) return null;
        typeInstances[fd]=true;
        scope(exit) { typeInstances.remove(fd); functions.remove(fd); }
        return paren(functionBody(fd));
    }

    // A square application to types instantiates a single polymorphic Lean
    // declaration. The argument of the ordinary call is evaluated only once.
    string typeApplication(CallExp c, Locals env, Expression answer) {
        auto inst=cast(CallExp)c.e;
        if(!inst || !inst.isSquare || c.isSquare) return null;
        auto id=cast(Identifier)inst.e;
        if(!id || !id.meaning) return null;
        auto outer=cast(FunctionDef)id.meaning.canonicalSource;
        auto arrow=cast(FunTy)inst.type;
        if(arrow) if(auto bound=lookup(id.meaning,env)) {
            if(auto state=id.meaning in localRows) {
                auto pair=(*state).isTupleTy;
                return argument(inst.arg,ℕt(),env,answer,(n)=>
                    argument(c.arg,pair[1],env,answer,(xs)=>
                        "assign " ~ paren(product(pair,[n,xs])) ~ " " ~ bound));
            }
            auto tuple=cast(TupleExp)inst.arg;
            auto types=tuple ? tuple.e : [inst.arg];
            auto f=bound;
            foreach(t;types) {
                auto actual=staticTypeValue(t);
                if(!actual) throw unsupported(c);
                f~=" " ~ carrier(unfoldTypeVariables(actual));
            }
            return argument(c.arg,arrow.dom,env,answer,(v)=>"assign " ~ paren(v) ~ " " ~ paren(f));
        }
        auto lambda=instanceBody(outer);
        if(!arrow || !lambda) return null;
        auto fd=lambda.fd;
        auto tuple=cast(TupleExp)inst.arg;
        auto args=outer.isTuple && tuple?tuple.e:[inst.arg];
        if(args.length!=outer.params.length) return null;
        string actuals;
        string[] types;
        bool sharedLayout;
        bool[string] used;
        foreach(i,p;outer.params) {
            if(!cast(TypeTy)p.vtype) return null;
            auto t=staticTypeValue(args[i]);
            if(!t) return null;
            t=unfoldTypeVariables(t);
            string actual;
            if(!cast(VectorTy)t) if(auto alias_=cast(Identifier)args[i])
                actual=lookup(alias_.meaning,env);
            if(!actual) actual=carrier(t);
            types~=actual;
            if(actual in used) sharedLayout=true;
            used[actual]=true;
            actuals~=" " ~ actual;
        }
        // Products are represented by a pair prefix and a homogeneous
        // suffix. Instantiating two different formals with the same
        // carrier can join their fields into a single vector. In that case
        // lay out the function at this application, including its body.
        auto joint=jointArguments(c,jointSources);
        if(sharedLayout || joint.length) {
            string definition;
            auto name=local(outer.getName,text("inst",++serial));
            {
                auto saved=typeBinders;
                typeBinders=saved.dup;
                scope(exit) typeBinders=saved;
                foreach(i,p;outer.params) {
                    typeBinders[p]=types[i];
                    if(p.name && p.name.meaning) typeBinders[p.name.meaning]=types[i];
                }
                foreach(d;fd.capturedDecls) if(!lookup(d,typeBinders)) throw unsupported(c);
                auto enclosing=jointSources;
                if(joint.length) jointSources=joint;
                scope(exit) jointSources=enclosing;
                definition="let " ~ name ~ " : " ~ carrier(fd.ftype.dom) ~ " → " ~
                    (checked?"Checked ":"Program ") ~ carrier(fd.ret) ~ " :=\n  " ~
                    indent(functionValue(lambda,null)) ~ "\n";
            }
            auto call=argument(c.arg,arrow.dom,env,answer,(v)=>"assign " ~ paren(v) ~ " " ~ name);
            return "\n  " ~ indent(definition ~ call);
        }
        auto name=local(outer.getName,"call");
        if(auto prior=outer in functions) {
            if(*prior!=name) throw unsupported(c);
        } else {
            functions[outer]="self";
            auto saved=typeBinders;
            typeBinders=saved.dup;
            scope(exit) typeBinders=saved;
            string binders;
            foreach(p;outer.params) {
                auto binder=local(p.getName);
                typeBinders[p]=binder;
                if(p.name && p.name.meaning) typeBinders[p.name.meaning]=binder;
                binders~=typeParameter(binder);
            }
            foreach(d;fd.capturedDecls) if(!lookup(d,typeBinders)) throw unsupported(c);
            auto body=functionValue(lambda,null);
            helpers~=name ~ binders ~ " : " ~ carrier(fd.ftype.dom) ~ " → "
                ~ (checked?"Checked ":"Program ") ~ carrier(fd.ret) ~ " :=\n  " ~ indent(body) ~ "\n\n";
            functions[outer]=name;
        }
        return argument(c.arg,arrow.dom,env,answer,(v)=>
            "assign " ~ paren(v) ~ " " ~ paren(name ~ actuals));
    }

    Expression[Declaration] localRows;

    // Evaluate the prefix of a curried family once. A partial application
    // captures its arguments before constructing the remaining closures.
    // A full application passes the last dimension and row together.
    string curriedRowCall(CallExp c, Locals env, Expression answer,
                          Declaration binding=null, Locals inner=null, Finish next=null) {
        auto size=cast(CallExp)c.e;
        auto result=cast(FunTy)c.type;
        bool partial=result && result.isSquare;
        if(c.isSquare || (!partial && (!size || !size.isSquare || !cast(CallExp)size.e))) return null;
        CallExp[] prefix;
        Expression head=partial?c:size.e;
        while(auto call=cast(CallExp)head) {
            prefix=call ~ prefix;
            head=call.e;
        }
        auto id=cast(Identifier)head;
        auto root=id && id.meaning?cast(FunctionDef)id.meaning.canonicalSource:null;
        if(!root || root.context || root.capturedDecls.length) return null;
        FunctionDef child(FunctionDef parent) {
            if(!parent.body_ || parent.body_.s.length!=1) return null;
            auto ret=cast(ReturnExp)parent.body_.s[0];
            auto lambda=ret?cast(LambdaExp)ret.e:null;
            return lambda?lambda.fd:null;
        }
        auto previous=dimensions;
        dimensions=previous.dup;
        scope(exit) dimensions=previous;
        Locals captures;
        Expression[] types;
        string[] args;
        Declaration[] rows;
        auto indices=root;
        foreach(i,call;prefix) {
            if(!indices || indices.isSquare!=call.isSquare || indices.isTuple || indices.params.length!=1)
                return null;
            auto p=indices.params[0];
            if(call.isSquare) {
                if(p.vtype !is ℕt()) return null;
                if(auto width=knownWidth(call.arg)) dimensions[p]=width;
            }
            auto name=local(p.getName,text("arg",i));
            captures[p]=name;
            // A producer may return a row even at a literal length. Keep
            // the shared draw and its lookup instead of reifying fields.
            auto vector=cast(VectorTy)p.vtype;
            if(vector && (rowProducer(call.arg) || aliasesRow(call.arg) || rowElement(call.arg.type))) {
                rows~=p;
                types~=arrayTy(vector.next);
            } else types~=shape(p.vtype);
            args~=name;
            indices=child(indices);
        }
        if(!indices || !indices.isSquare || indices.params.length!=1 || indices.params[0].vtype !is ℕt())
            return null;
        auto fd=child(indices);
        if(!fd || fd.isSquare || fd.isTuple || fd.params.length!=1 || !cast(VectorTy)fd.params[0].vtype)
            return null;
        auto row=fd.params[0].vtype;
        if(!rowElement(row)) return null;
        auto state=tupleTy([ℕt(),row]);
        auto name=binding?inner[binding]:local(root.getName,"call");
        string body;
        {
            auto outer=openedArrays;
            openedArrays=outer.dup;
            scope(exit) openedArrays=outer;
            foreach(p;rows) openedArrays[p]=Storage.array;
            if(partial && !binding) {
                body=point("closure " ~ paren(functionBody(indices,captures,true)));
                functions.remove(indices);
            } else {
                body=functionBody(fd,captures,true,indices,state);
                functions.remove(fd);
            }
        }
        auto decl="let " ~ name ~ " : " ~ carrier(state) ~ " → " ~ (checked?"Checked ":"Program ") ~
            carrier(fd.ret) ~ " :=\n  " ~ indent(body) ~ "\n";
        string apply(size_t i) {
            if(i<prefix.length)
                return argument(prefix[i].arg,types[i],env,answer,(v) {
                    import std.algorithm : startsWith;
                    // A successful argument already inside its evaluation
                    // continuation needs no second Option.bind. Give Lean a
                    // shared let before it compares the two recursive bodies.
                    // Partial arguments must still short-circuit on failure.
                    if(v.startsWith("some "))
                        return "let " ~ args[i] ~ " : " ~ carrier(types[i]) ~ " := " ~
                            v["some ".length..$] ~ "\n" ~ apply(i+1);
                    return "assign " ~ paren(v) ~ " fun " ~ args[i] ~ " =>\n" ~ apply(i+1);
                });
            if(binding) {
                localRows[binding]=state;
                scope(exit) localRows.remove(binding);
                return decl ~ next(inner);
            }
            if(partial) return body;
            return decl ~ argument(size.arg,ℕt(),env,answer,(n)=>
                argument(c.arg,row,env,answer,(v)=>
                    "assign " ~ paren(product(state.isTupleTy,[n,v])) ~ " " ~ name));
        }
        return apply(0);
    }

    bool[string][FunctionDef] tupleFamilies;

    // Read each natural witness once, left to right, before evaluating
    // the ordinary arguments. Several rows can share a witness.
    string dependentTupleCall(CallExp c, Locals env, Expression answer, bool strictLet,
                              string binder=null,string continuation=null,Stateful stateful=null) {
        auto inst=cast(CallExp)c.e;
        if(!inst || !inst.isSquare || c.isSquare) return null;
        auto id=cast(Identifier)inst.e;
        auto outer=id && id.meaning?cast(FunctionDef)id.meaning.canonicalSource:null;
        if(!outer || !outer.isSquare || !outer.params.length ||
           !outer.body_ || outer.body_.s.length!=1 || outer.capturedDecls.length || outer.context) return null;
        foreach(p;outer.params) if(p.vtype !is ℕt()) return null;
        auto indices=[inst.arg];
        if(outer.params.length>1) {
            auto tuple=cast(TupleExp)inst.arg;
            if(!tuple || tuple.e.length!=outer.params.length) return null;
            indices=tuple.e;
        }
        auto ret=cast(ReturnExp)outer.body_.s[0];
        auto lambda=ret?cast(LambdaExp)ret.e:null;
        auto fd=lambda?lambda.fd:null;
        if(!fd || !fd.body_ || !fd.params.length) return null;
        bool producesRow=cast(VectorTy)fd.ret && rowElement(c.type);
        auto tuple=fd.isTuple?cast(TupleExp)c.arg:null;
        auto values=tuple?tuple.e:[c.arg];
        bool consumesRow;
        if(values.length==fd.params.length)
            foreach(i,value;values) if(cast(VectorTy)fd.params[i].vtype &&
                (rowElement(value.type) || rowProducer(value) || compactRow(value))) consumesRow=true;
        // Mixed calls still need their statically sized fields. Only carry
        // all witnesses in a common state when none are specialized.
        if(fd.isTuple && consumesRow)
            foreach(e;indices) if(knownWidth(e)) consumesRow=false;
        if(producesRow || consumesRow) {
            if(fd.isTuple && (!tuple || values.length!=fd.params.length)) return null;
            // A producer or consumer of a dynamic row can recurse with
            // another length. Carry its natural witnesses in the state,
            // including those used only to construct the result.
            auto actual=indices ~ values;
            Expression[] types;
            foreach(p;outer.params) types~=p.vtype;
            foreach(p;fd.params) types~=p.vtype;
            auto state=tupleTy(types);
            string fn;
            if(fd in functions) fn=functionName(fd,c);
            else {
                auto body=functionBody(fd,null,true,outer,state);
                fn=local(outer.getName,"row");
                functions[fd]=fn;
                stateHelpers~=fn;
                helpers~=fn ~ " : " ~ carrier(state) ~ " → " ~ (checked?"Checked ":"Program ") ~
                    carrier(fd.ret) ~ " :=\n  " ~ indent(body) ~ "\n\n";
            }
            // Each witness and each ordinary operand is consumed once.
            // A mutating method publishes its receiver before the next
            // operand, even if the result row has length zero.
            string applyRow(size_t i,string[] args,Locals live) {
                if(i<actual.length) {
                    auto e=actual[i], t=types[i];
                    if(stateful && hasReceiverCall(e))
                        return effect(e,live,answer,(x,after)=>applyRow(i+1,args~widenValue(x,e.type,t),after));
                    return argument(e,t,live,answer,(x)=>applyRow(i+1,args~x,live));
                }
                auto call="assign " ~ paren(product(state.isTupleTy,args)) ~ " " ~ fn;
                if(stateful) {
                    auto draw=fresh();
                    return sequence(call,draw,stateful("some " ~ draw,live),answer);
                }
                if(binder) return sequence(call,binder,continuation,answer);
                if(!producesRow || strictLet) return call;
                auto row=fresh();
                return sequence(call,row,point("some " ~ row),answer);
            }
            return applyRow(0,null,env);
        }
        if(stateful) return null;
        // Fixed-width vectors have the same finite carrier as products.
        // Instantiate their length indices at the argument boundary too.
        // A caller can already have specialized the witness even when
        // the operand's syntax still names its original dimension.
        auto arrow=cast(FunTy)inst.type;
        if(!arrow || binder || !fd.isTuple && !(cast(VectorTy)fd.ftype.dom && shape(c.arg.type).isTupleTy)) return null;
        // The same consumer can be called with a mix of literal and
        // runtime indices. Keep the fixed fields at the checked widths.
        auto previous=dimensions;
        dimensions=previous.dup;
        scope(exit) dimensions=previous;
        string suffix;
        foreach(i,p;outer.params) if(auto k=knownWidth(indices[i])) {
            dimensions[p]=k;
            suffix~=text("_",i,"x",k.asIntegerConstant().get());
        }
        auto name=local(outer.getName,"call" ~ suffix);
        if(!tupleFamilies.get(outer,null).get(suffix,false)) {
            tupleFamilies[outer][suffix]=true;
            Locals inner;
            string params;
            foreach(n;outer.params) {
                inner[n]=local(n.getName);
                params~=" (" ~ inner[n] ~ " : ℕ)";
            }
            auto body=functionBody(fd,inner,true);
            functions.remove(fd);
            stateHelpers~=name;
            helpers~=name ~ params ~ " : " ~ carrier(fd.ftype.dom) ~ " → "
                ~ (checked?"Checked ":"Program ") ~ carrier(fd.ret) ~ " :=\n  " ~ indent(body) ~ "\n\n";
        }
        string apply(size_t i,string fn) {
            // The instantiated domain names the caller's witnesses. Using
            // the formal ones here can turn a single computed tuple into
            // several conversions, changing the strict bind structure.
            if(i==indices.length)
                return argument(c.arg,arrow.dom,env,answer,(args)=>"assign " ~ paren(args) ~ " " ~ paren(fn));
            auto index=indices.length==1?"index":text("index",i);
            return read(indices[i],env,answer,(size)=>
                "assign " ~ paren(castValue(size,indices[i].type,ℕt())) ~ " fun " ~ index ~ " =>\n" ~
                apply(i+1,fn ~ " " ~ index));
        }
        return apply(0,name);
    }

    string functionName(FunctionDef fd, Expression c) {
        string callee;
        if(auto f=fd in functions) {
            callee=*f;
            if(callee=="self") {
                if(fd !is current) {
                    // A helper in a mutual cycle closes over an enclosing
                    // fixed point. Keep the path back to that point local.
                    foreach_reverse(frame;active) {
                        if(frame is fd) {
                            callsSelf[fd]=true;
                            if(fd !in backEdges) backEdges[fd]=local(fd.getName,text("recur",active.length));
                            return backEdges[fd];
                        }
                        scoped[frame]=true;
                    }
                    throw unsupported(c);
                }
                callsSelf[fd]=true;
            }
        } else {
            if(fd.capturedDecls.length || fd.context) throw unsupported(c);
            auto body=functionBody(fd);
            callee=local(fd.getName,"call");
            auto arrow=fd.params.length?carrier(fd.ftype.dom) ~ " → ":"";
            auto definition=callee ~ " : " ~ arrow ~ (checked?"Checked ":"Program ") ~
                carrier(fd.ret) ~ " :=\n  " ~ indent(body);
            if(scoped.remove(fd)) {
                functions.remove(fd);
                return paren("\n  " ~ indent("let " ~ definition ~ "\n" ~ callee));
            }
            functions[fd]=callee;
            if(callbacks.remove(fd) && fd.params.length) rankHints(fd,callee);
            stateHelpers~=callee;
            helpers~=definition ~ "\n\n";
        }
        return callee;
    }

    // Match the checked prelude declarations, never the spelling alone.
    // In particular, a user helper named sample must retain its own body.
    string lawOperation(CallExp c, Locals env, Expression resultType) {
        if(!checked || c.isSquare) return null;
        import ast.semantic_ : isPreludeSymbol;
        auto inst=cast(CallExp)c.e;
        auto op=inst && inst.isSquare ? isPreludeSymbol(cast(Identifier)inst.e) : isPreludeCall(c);
        if(op=="infer") {
            auto arrow=cast(FunTy)c.arg.type;
            if(!arrow || arrow.dom !is unit) throw unsupported(c);
            auto infer="inferLaw (α := " ~ carrier(arrow.cod) ~ ") ";
            if(auto f=functionValue(c.arg,env)) return infer ~ paren(f);
            return read(c.arg,env,resultType,(v)=>infer ~ "fun _ => applyClosure " ~ paren(v) ~ " (some ())");
        }
        if(op=="ChiSquared") {
            continuous = true;
            return argument(c.arg,ℝ(),env,resultType,(v)=>"chiSquaredLaw " ~ paren(v));
        }
        if(op=="NegBinomial") {
            auto args=cast(TupleExp)c.arg;
            if(!args || args.e.length!=2) throw unsupported(c);
            return argument(args.e[0],ℝ(),env,resultType,(x)=>argument(args.e[1],ℝ(),env,resultType,(y)=>
                "negBinomialLaw " ~ paren(x) ~ " " ~ paren(y)));
        }
        if(op=="Flip" || op=="Bernoulli" || op=="Geometric" || op=="Gauss" ||
           op=="Gamma" || op=="Beta" || op=="Weibull" || op=="Exponential" || op=="Laplace" || op=="Uniform") {
            continuous |= op=="Gauss" || op=="Gamma" || op=="Beta" || op=="Weibull" || op=="Exponential" || op=="Laplace" || op=="Uniform";
            auto arrow=cast(FunTy)c.e.type;
            if(!arrow) throw unsupported(c);
            auto name=op=="Uniform"?"uniformLaw":op=="Geometric"?"geometricLaw":op=="Gauss"?"gaussLaw":
                op=="Gamma"?"gammaLaw":op=="Beta"?"betaLaw":op=="Weibull"?"weibullLaw":op=="Exponential"?"exponentialLaw":op=="Laplace"?"laplaceLaw":"flipLaw";
            return argument(c.arg,arrow.dom,env,resultType,(v)=>name ~ " " ~ paren(v));
        }
        if(op!="sample" && op!="errorPr" && op!="expectation") return null;
        auto dist=cast(CallExp)c.arg.type;
        if(!dist || !dist.isSquare || isPreludeSymbol(cast(Identifier)dist.e)!="Distribution")
            throw unsupported(c);
        if(op=="errorPr") return read(c.arg,env,resultType,(v)=>point("errorPr " ~ paren(v)));
        auto arrow=cast(FunTy)c.e.type;
        if(!arrow) throw unsupported(c);
        auto operation=op=="expectation"?"expectationLaw":"sampleLaw";
        return argument(c.arg,arrow.dom,env,resultType,(v)=>operation ~ " " ~ paren(v));
    }

    // A known-length vector stores one evaluation of its initializer in
    // every position, even when the initializer itself is probabilistic.
    string fixedVector(CallExp c, VectorTy v, ITupleTy fields, Locals env, Expression answer) {
        import ast.semantic_ : isPreludeSymbol;
        auto f=c.e;
        if(auto inst=cast(CallExp)f) if(inst.isSquare) f=inst.e;
        if(isPreludeSymbol(cast(Identifier)f)!="vector") return null;
        auto args=cast(TupleExp)c.arg;
        if(!args || args.e.length!=2) throw unsupported(c);
        return read(args.e[0],env,answer,(n)=>read(args.e[1],env,answer,(entry) {
            string[] items;
            foreach(j;0..fields.length) {
                visit();
                items~=widenValue(entry,args.e[1].type,v.next);
            }
            return point(product(fields,items));
        }));
    }

    string interval(ForRange r,scope string delegate(Expression) bound) {
        auto result="range " ~ bound(r.left) ~ " " ~ bound(r.right);
        if(r.step) result~=" (step := " ~ bound(r.step) ~ ")";
        if(r.leftExclusive) result~=" (leftOpen := true)";
        if(!r.rightExclusive) result~=" (rightOpen := false)";
        return paren(result ~ " (_nonzero := of_decide_eq_true rfl)");
    }

    string rangeIndex(Expression ty) {
        switch(isNumericTy(ty)) {
            case NumericType.Bool: return "(fun i => decide (i ≠ 0))";
            case NumericType.ℕt: return "Int.toNat";
            case NumericType.ℤt: return "id";
            default: throw unsupported(ty);
        }
    }

    // The element function captures the environment before iteration.
    // A runtime vector can feed a local binding directly, including the
    // case where a zero stride faults before the continuation is entered.
    string comprehension(VectorForExp v,Locals env,Expression answer,string target=null,string rest=null) {
        auto fd=v.fd;
        if(!fd || fd.params.length!=1) throw unsupported(v);
        auto index=fd.params[0].vtype;
        auto body=paren(functionBody(fd,env,true));
        functions.remove(fd);
        auto r=v.fe.aggr.isRange;
        auto c=v.fe.aggr.isContainer;
        auto suffix=checked?"Checked":"";
        bool compact=compactRow(v) && (target || rowElement(answer));
        if(v.type.isTupleTy && !compact) {
            fixedComprehensions=true;
            string collect(string entries) {
                return "collectFields" ~ suffix ~ " " ~ paren(entries) ~ " " ~ body;
            }
            if(r) return collect("rangeEntries " ~ interval(r,&constant) ~ " " ~ rangeIndex(index));
            if(!c || !c.e.type.isTupleTy) throw unsupported(v);
            // A mixed tuple supplies one common carrier to the element function.
            auto input=vectorTy(index,c.e.type.isTupleTy.length);
            return read(c.e,env,answer,(xs)=>
                collect("vectorEntries " ~ paren(widenValue(xs,c.e.type,input))));
        }
        if(!compact && !rowElement(v.type)) throw unsupported(v);
        unions=true;
        string result(string run) {
            if(target) return sequence(run,target,rest,answer);
            auto row=fresh();
            return sequence(run,row,point("some " ~ row),answer);
        }
        if(c && rowElement(c.e.type))
            return read(c.e,env,answer,(xs)=>result("collectRow" ~ suffix ~
                " (rowLength " ~ paren(xs) ~ ") (lookupRow " ~ paren(xs) ~ ") " ~ body));
        if(!r || r.step && (!checked || r.leftExclusive || !r.rightExclusive)) throw unsupported(v);
        auto project=index is ℕt()?"naturalPosition":index is ℤt()?"integerPosition":
            index is Bool()?"nonzeroZ":null;
        if(!project) throw unsupported(v);
        return read(r.left,env,answer,(lower)=>read(r.right,env,answer,(upper){
            auto lo=widenValue(lower,r.left.type,ℤt());
            auto hi=widenValue(upper,r.right.type,ℤt());
            if(r.leftExclusive) lo="addZ " ~ paren(lo) ~ " (some 1)";
            if(!r.rightExclusive) hi="addZ " ~ paren(hi) ~ " (some 1)";
            if(r.step) return read(r.step,env,answer,(stride) {
                auto step=widenValue(stride,r.step.type,ℤt());
                auto row=target?target:fresh();
                auto use=target?rest:point("some " ~ row);
                return "collectStride " ~ paren(lo) ~ " " ~ paren(hi) ~ " " ~ paren(step) ~ " " ~
                    project ~ " " ~ body ~ " fun " ~ row ~ " =>\n" ~ use;
            });
            return result("collectRange" ~ suffix ~ " " ~ paren(lo) ~ " " ~ paren(hi) ~ " " ~ project ~ " " ~ body);
        }));
    }

    // The checker can prove a row has a fixed length without changing its
    // storage. A coercion must check that length before the same projection.
    string fixedRow(Expression e, Expression src, VectorTy target, Locals env,
                    Expression answer, bool testLength, Then next) {
        unions=true;
        auto row=fresh();
        auto result=projectRow(row,src,target,testLength,next);
        return read(e,env,answer,(v)=>"assign " ~ paren(v) ~ " fun " ~ row ~ " =>\n" ~ result);
    }

    string projectRow(string row, Expression src, VectorTy target, bool testLength, Then next) {
        auto fixed=target.isTupleTy;
        string[] entries;
        foreach(i;0..fixed.length) {
            visit();
            entries~=widenValue(text("rowEntry ",row," ",i),src,target.next);
        }
        auto result=next(product(fixed,entries));
        if(testLength) {
            auto length=text("some (",fixed.length," : ℤ)");
            auto guard="eqZ (toInt (some " ~ row ~ ".1)) " ~ paren(length);
            result="check " ~ paren(guard) ~ " <|\n" ~ result;
        }
        return result;
    }

    bool rowOperand(Expression e) {
        if(rowProducer(e) || aliasesRow(e) || rowElement(e.type)) return true;
        auto cat=cast(CatExp)e;
        return cat && (rowOperand(cat.e1) || rowOperand(cat.e2));
    }

    string refinedRow(Expression e, Expression wanted, Locals env, Expression answer, Then next) {
        auto target=cast(VectorTy)wanted;
        // A fixed sum of lengths does not change how the individual
        // producers store their results. Join the two lookups first.
        if(auto cat=cast(CatExp)e) if(auto v=cast(VectorTy)shape(e.type))
            if(v.isTupleTy && rowOperand(e) && (rowElement(wanted) || target && target.isTupleTy)) {
                unions=true;
                auto storage=arrayTy(v.next);
                string view(string xs) { return "(mapRow " ~ paren(xs) ~ " (fun entry => entry))"; }
                auto joined=argument(cat.e1,storage,env,storage,(x)=>argument(cat.e2,storage,env,storage,(y)=>
                    point("concatRows " ~ view(x) ~ " " ~ view(y))));
                auto row=fresh();
                auto result=rowElement(wanted)?next(castValue("some " ~ row,storage,wanted))
                    :projectRow(row,v.next,target,false,next);
                return sequence(joined,row,result,answer);
            }
        if(!target || !target.isTupleTy || !aliasesRow(e,wanted)) return null;
        auto source=withoutIdentityAnnotations(e);
        auto v=cast(VectorTy)source.type;
        return v?fixedRow(source,v.next,target,env,answer,false,next):null;
    }

    string program(Expression e, Locals env, Expression resultType, bool strictLet=false) {
        visit();
        if(auto l=cast(LetExp)e) if(auto f=l.isForward(true)) {
            if(strictLet && isEqual(f.type,resultType,null)) {
                if(auto v=value(f,env)) return (checked?"evaluatedChecked ":"evaluated ") ~ paren(v);
                return read(f,env,resultType,(v)=>point(v));
            }
            return program(f,env,resultType);
        }
        if(auto a=cast(AssertExp)e) if(checked) {
            if(isFalse(a.e)) return "check (some false) reject";
            if(resultType is unit)
                return read(a.e,env,resultType,(p)=>"check " ~ paren(p) ~ " (ok (some ()))");
        }
        if(auto u=cast(UnionTy)resultType) if(!cast(UnionTy)e.type)
            return packedArgument(e,u,env,resultType,(v)=>point(v));
        if(auto a=cast(ArrayTy)resultType) if(cast(VectorTy)e.type) {
            if(auto id=cast(Identifier)e) if(storage(id.meaning)==Storage.compactVector)
                return point(widenValue(atomic(e,env),shape(e.type,id.meaning),resultType));
            if(auto row=rowValue(e,a.next,env,resultType,(v)=>point(v))) return row;
        }
        if(rowElement(resultType) && e.type.isTupleTy) {
            if(auto comp=cast(VectorForExp)e) if(compactRow(comp)) return comprehension(comp,env,resultType);
            if(auto call=readProducer(e,env,resultType,&point,resultType)) return call;
        }
        if(auto row=refinedRow(e,resultType,env,resultType,&point)) return row;
        if(auto o=cast(OpenExp)e) return openValue(o,env,resultType,(v)=>point(castValue(v,e.type,resultType)));
        if(auto v=atomic(e,env)) return point(widenValue(v,e.type,resultType));
        if(auto id=cast(Identifier)e) if(auto init=id.getInitializer())
            return program(init,null,resultType,strictLet);
        if(auto a=cast(TypeAnnotationExp)e) {
            if(checked && a.type is resultType) {
                auto from=a.e.type;
                if(a.type is ℕt() && (from is ℤt() || from is ℚt() || from is ℝ())) {
                    auto op=from is ℤt()?"naturalOfInt":from is ℚt()?"naturalOfRat":"naturalOfReal";
                    return read(a.e,env,resultType,(v)=>op ~ " " ~ paren(v));
                }
                if(a.type is ℤt() && (from is ℚt() || from is ℝ()))
                    return read(a.e,env,resultType,(v)=>"integerOfReal " ~ paren(castValue(v,from,ℝ())));
            }
            if(auto target=cast(VectorTy)shape(a.type)) if(!target.isTupleTy && rowElement(resultType) &&
                checked && a.annotationType==TypeAnnotationType.coercion) {
                // A runtime dimension must match the operand's actual length.
                // Widen the elements only after this check has succeeded.
                unions=true;
                auto size=witnessValue(target.num,env);
                return argument(a.e,arrayTy(target.next),env,resultType,(v) {
                    auto row=fresh();
                    auto test="eqZ (toInt (rowLength " ~ row ~ ")) (toInt " ~ paren(size) ~ ")";
                    return "let " ~ row ~ " : Option " ~ carrier(target) ~ " := " ~ v ~ "\n" ~
                        "check " ~ paren(test) ~ " <|\n" ~ point(widenValue(row,target,resultType));
                });
            }
            if(auto src=rowElement(a.e.type)) if(auto target=cast(VectorTy)a.type) {
                if(target.isTupleTy) {
                    bool checkLength=a.annotationType==TypeAnnotationType.coercion;
                    if(checkLength && !checked || !isEqual(target,resultType,null)) throw unsupported(a);
                    return fixedRow(a.e,src,target,env,resultType,checkLength,&point);
                }
            }
            // An explicit array annotation has the same conversion as
            // an array result, including a literal's finite lookup.
            if(cast(ArrayTy)a.type && cast(VectorTy)a.e.type && isEqual(a.type,resultType,null))
                return program(a.e,env,a.type,strictLet);
            if(cast(VectorTy)a.type && shape(a.type).isTupleTy && withoutIdentityAnnotations(a) !is a)
                return program(a.e,env,resultType,strictLet);
            if(rowElement(a.type) && rowElement(a.e.type))
                return read(a.e,env,resultType,(v)=>point(castValue(v,a.e.type,a.type)));
            // A length can itself be a checked conversion, for example
            // vector(n coerce ℕ, v).length. Widen only after the check.
            if(checked && isNumericTy(a.type) && isNumericTy(resultType)>isNumericTy(a.type))
                return read(a,env,resultType,(v)=>point(widenValue(v,a.type,resultType)));
            if(!isNumericTy(a.e.type) || isNumericTy(a.type)<isNumericTy(a.e.type)) throw unsupported(a);
            if(a.type is resultType) return program(a.e,env,resultType);
        }
        if(!isEqual(e.type,resultType,null)) {
            if(cast(TupleExp)e && resultType.isTupleTy)
                return argument(e,resultType,env,resultType,(v)=>point(v));
            return read(e,env,resultType,(v)=>point(widenValue(v,e.type,resultType)));
        }
        // An explicit let has a lexical scope. A draw in the prefix is
        // sampled once, and only the body sees the new bindings.
        if(auto l=cast(LetExp)e) {
            checkedLets |= checked;
            return statements(l.s.s,env.dup,resultType,(inner)=>program(l.e,inner,resultType,true));
        }
        if(auto s=cast(SliceExp)e) {
            if(auto xs=value(e,env)) return point(xs);
            if(checked && rowElement(s.type)) return sliceProgram(s,s.type,env,resultType);
            if(checked && rowElement(s.e.type)) if(auto fixed=shape(s.type).isTupleTy) {
                slices=unions=true;
                // sliceKernel folds first+j only for an integer constant.
                // Use the same projection, with the signed bounds intact.
                auto start=s.l.asIntegerConstant(true);
                if(start) literalSlice=true;
                return read(s.e,env,resultType,(xs)=>read(s.l,env,resultType,(lo)=>read(s.r,env,resultType,(hi)=>
                    text(start ? "checkedLiteralSlice " : "checkedFieldsSlice ",fixed.length," ",paren(xs)," ",
                        paren(widenValue(lo,s.l.type,ℤt()))," ",paren(widenValue(hi,s.r.type,ℤt()))))));
            }
        }
        if(auto v=cast(VectorForExp)e) return comprehension(v,env,resultType);
        if(auto t=cast(TupleExp)e) return literal(t,t.e,env);
        if(auto v=cast(VectorExp)e) return literal(v,v.e,env);
        if(auto i=cast(IndexExp)e) {
            auto fields=aliasesRow(i.e)?null:shape(i.e.type).isTupleTy;
            // A proved-safe dynamic index can also read a computed row
            // (e.g. a field). Bind the row before evaluating the index.
            if(!fields && !checked && rowElement(i.e.type) && isSubtype(i.a.type,ℕt())) {
                unions=true;
                return read(i.e,env,resultType,(row)=>read(i.a,env,resultType,(index)=>
                    point("readEntry " ~ paren(row) ~ " " ~ paren(castValue(index,i.a.type,ℕt())))));
            }
            if(!fields && checked && (cast(VectorTy)i.e.type || cast(ArrayTy)i.e.type)) {
                unions=true;
                auto signed=i.a.type is ℤt();
                auto op=signed?"rowIndexZ ":"rowIndex ";
                return read(i.e,env,resultType,(row)=>read(i.a,env,resultType,(index)=>
                    op ~ paren(row) ~ " " ~ paren(castValue(index,i.a.type,signed?ℤt():ℕt()))));
            }
            // A fixed global index can be written as an expression. Keep
            // its computation in the source instead of substituting a slot.
            if(fields && !checked && cast(VectorTy)i.e.type && !cast(LiteralExp)i.a &&
               isSubtype(i.a.type,ℕt()) && i.a.asIntegerConstant(true))
                return read(i.e,env,resultType,(xs)=>read(i.a,env,resultType,(index)=>
                    point("Tensor.getValue " ~ paren(xs) ~ " " ~ paren(castValue(index,i.a.type,ℕt())))));
            if(fields && checked && cast(VectorTy)i.e.type && !cast(LiteralExp)i.a &&
               isNumericTy(i.a.type)<=NumericType.ℤt) {
                unions=true;
                auto signed=i.a.type is ℤt();
                auto op=signed?"vectorIndexZ ":"vectorIndex ";
                return read(i.e,env,resultType,(xs)=>read(i.a,env,resultType,(index)=>
                    op ~ paren(xs) ~ " " ~ paren(castValue(index,i.a.type,signed?ℤt():ℕt()))));
            }
            auto j=fieldIndex(i);
            if(j==size_t.max) throw unsupported(i);
            return read(i.e,env,resultType,(v)=>point(castValue(projection(fields,v,j),fields[j],resultType)));
        }
        if(auto f=cast(FieldExp)e) if(auto body=memberProgram(f,env,resultType)) return body;
        if(auto f=cast(FieldExp)e) if(f.f.name=="length" && !f.f.meaning) {
            if(checked) if(auto s=cast(SliceExp)f.e) if(!s.type.isTupleTy) {
                unions=slices=true;
                return read(s.e,env,resultType,(xs)=>read(s.l,env,resultType,(lo)=>read(s.r,env,resultType,(hi) {
                    auto fields=aliasesRow(s.e)?null:shape(s.e.type).isTupleTy;
                    auto size=fields?text("some (",fields.length," : ℤ)"):"toInt (rowLength " ~ paren(xs) ~ ")";
                    return "sliceLength " ~ paren(size) ~ " " ~ paren(widenValue(lo,s.l.type,ℤt())) ~
                        " " ~ paren(widenValue(hi,s.r.type,ℤt()));
                })));
            }
            if(auto t=shape(f.e.type).isTupleTy)
                return read(f.e,env,resultType,(v)=>point(text("some (",t.length," : ℕ)")));
            if(cast(VectorTy)f.e.type || cast(ArrayTy)f.e.type) {
                unions=true;
                return read(f.e,env,resultType,(v)=>point("rowLength " ~ paren(v)));
            }
        }
        if(auto c=cast(CallExp)e) {
            // A strict local binding already consumes the call's kernel.
            // The extra read and return belong to a row used as a result,
            // just as for an application with a dependent tuple argument.
            if(!strictLet && rowElement(resultType))
                if(auto call=readProducer(c,env,resultType,&point)) return call;
            // A direct return uses the same instantiated carrier as a
            // local binding, even when the width came through another call.
            if(auto v=cast(VectorTy)shape(resultType)) {
                if(auto t=v.isTupleTy) {
                    if(auto init=fixedVector(c,v,t,env,resultType)) return init;
                } else if(auto row=rowConstructor(e,v.next,env,resultType,(x)=>point(x))) return row;
            }
            if(auto term=memberCall(c,env,resultType)) return term;
            if(auto term=lawOperation(c,env,resultType)) return term;
            if(auto term=observedCall(c,env,resultType)) return term;
            if(isBuiltInCall(c)==BuiltIn.readCSV) return point(csvInput(c));
            if(zeroArray(c)) return argument(c.arg,ℕt(),env,resultType,(n)=>point(zeroRow(n)));
            if(checked && cast(ArrayTy)resultType) if(auto inst=cast(CallExp)c.e)
                if(inst.isSquare && isPreludeCall(inst)=="array") {
                    unions=true;
                    auto params=cast(FunTy)inst.type;
                    if(!params) throw unsupported(c);
                    auto fields=params.dom.isTupleTy;
                    if(!fields || fields.length!=2) throw unsupported(c);
                    return argument(c.arg,params.dom,env,resultType,(args)=>
                        "assign " ~ paren(args) ~ " fun pair =>\ncheckedArray " ~
                        paren(projection(fields,"some pair",0)) ~ " " ~ paren(projection(fields,"some pair",1)));
                }
            if(auto term=curriedRowCall(c,env,resultType)) return term;
            if(auto inst=cast(CallExp)c.e) if(auto array=arrayClosure(inst,env))
                return argument(c.arg,(cast(FunTy)inst.type).dom,env,resultType,(args)=>
                    "assign " ~ paren(args) ~ " " ~ paren(array));
            if(auto term=callbackCall(c,env,resultType)) return term;
            if(auto term=typeInstance(c)) return term;
            if(auto term=typeApplication(c,env,resultType)) return term;
            if(auto term=indexedApplication(c,env,resultType)) return term;
            if(auto term=dependentTupleCall(c,env,resultType,strictLet)) return term;
            auto name=isPreludeCall(c);
            if (name=="floor" || name=="ceil" || name=="sin" || name=="cos" ||
                name=="exp" || name=="abs") {
                auto op=name=="abs" ? "Value.abs" : "Functions." ~ name ~ "R.apply";
                return argument(c.arg,ℝ(),env,resultType,(v){
                    auto result="ret (" ~ op ~ " (some x))";
                    return "assign " ~ paren(v) ~ " fun x => " ~ (checked?"draw " ~ paren(result):result);
                });
            }
            if(checked && (name=="gauss" || name=="uniform" || name=="laplace" || name=="exponential")) {
                auto pair=cast(TupleExp)c.arg;
                bool checkedArgs=name=="exponential" ? !literalScale(c.arg,true) :
                    pair && pair.e.length==2 && (hasParameter(pair.e[1]) ||
                        (name=="uniform" ? hasParameter(pair.e[0]) : !literalScale(pair.e[1])));
                // A closed argument can still sample. Preserve its evaluation
                // order and casts before applying the checked prelude operation.
                if(checkedArgs || freshDraw(c.arg)) {
                    auto op=preludeOperation(name);
                    return argument(c.arg,(cast(FunTy)c.e.type).dom,env,resultType,
                        (v)=>op ~ " " ~ paren(v));
                }
            }
            if((name=="categorical" || name=="Categorical") && checked) {
                unions=true;
                auto operation=name=="categorical"?"categorical":"categoricalLaw";
                return argument(c.arg,arrayTy(ℝ()),env,resultType,(v)=>operation ~ " " ~ paren(v));
            }
            if(name=="log" && checked)
                return argument(c.arg,ℝ(),env,resultType,(v)=>"checkedLog " ~ paren(v));
            if(name=="binomial" || name=="negBinomial" || name=="uniformInt" || name=="geometric" || name=="poisson" ||
               name=="gamma" || name=="beta" || name=="weibull" || name=="cauchy" ||
               name=="chiSquared" || name=="rayleigh" || name=="studentT") {
                if(!checked) throw unsupported(c);
                continuous |= name!="binomial" && name!="negBinomial" && name!="uniformInt" && name!="geometric" && name!="poisson";
                if(name=="geometric" || name=="poisson" || name=="chiSquared" || name=="rayleigh" || name=="studentT")
                    return argument(c.arg,ℝ(),env,resultType,(v)=>name ~ " " ~ paren(v));
                auto args=cast(TupleExp)c.arg;
                if(!args || args.e.length!=2) throw unsupported(c);
                auto a=args.e[0], b=args.e[1];
                return argument(a,ℝ(),env,resultType,(x)=>argument(b,ℝ(),env,resultType,(y)=>
                    name ~ " " ~ paren(x) ~ " " ~ paren(y)));
            }
            if (name=="flip" || name=="bernoulli" || name=="uniform" || name=="gauss" ||
                    name=="exponential" || name=="laplace") {
                auto coin=name=="flip" || name=="bernoulli";
                if (coin && !literalCoin(c.arg)) {
                    auto op=preludeOperation(name);
                    return argument(c.arg,ℝ(),env,resultType,(v)=>op ~ " " ~ paren(v));
                }
                continuous |= !coin;
                auto args=cast(TupleExp)c.arg;
                // A location can be an arithmetic expression on earlier
                // draws. Evaluate it once in the same coordinate language
                // as a continuous observation, with the original casts.
                if((name=="gauss" || name=="laplace") && args && args.e.length==2) {
                    auto location=args.e[0];
                    if(hasParameter(location) && !(cast(Identifier)location && location.type is ℝ())) {
                        if(auto v=promotedLocation(location,env)) {
                            locationValues=true;
                            auto law=name ~ "Located " ~ paren(v) ~ " " ~ constant(args.e[1]) ~ validLiteral;
                            return checked?"draw " ~ paren(law):law;
                        }
                        auto m=fresh();
                        auto law=name ~ "At " ~ m ~ " " ~ constant(args.e[1]) ~ validLiteral;
                        return "assign " ~ paren(realCoordinate(location,env)) ~ " fun " ~ m ~ " =>\n" ~
                            (checked?"draw " ~ paren(law):law);
                    }
                }
                auto term=coin?"flip":name;
                foreach(i,a;args?args.e:[c.arg]) {
                    auto id=cast(Identifier)a;
                    if(!i && (name=="gauss" || name=="laplace") && id && id.type is ℝ()) {
                        auto v=lookup(id.meaning,env);
                        if(!v) throw unsupported(a);
                        term~="At " ~ v;
                    } else term~=" " ~ constant(a);
                }
                term~=validLiteral;
                return checked?"draw " ~ paren(term):term;
            }
            auto kind=isBuiltInCall(c);
            if(kind==BuiltIn.sampleFrom) if(auto d=literalKernel(c,env,resultType)) return d;
            // Ordinary parameters are values at entry, including arguments
            // that the caller sampled. A local stochastic prefix needs the
            // joint interpretation in functionBody instead.
            bool onlyParameters() {
                import std.algorithm : canFind;
                foreach(d,_;env) if(!current.params.canFind(d)) return false;
                return true;
            }
            if(auto summary=visitSummary(c))
                return read(c.arg,env,resultType,(unused)=>
                    checked && kind==BuiltIn.Expectation ? summary : point(summary));
            if(kind==BuiltIn.Marginal) {
                if(!checked && onlyParameters()) {
                    auto law="normalizedLaw " ~ paren(program(c.arg,env,c.arg.type));
                    return read(c.arg,env,resultType,(unused)=>point(law));
                }
            }
            if(checked && kind==BuiltIn.Expectation && onlyParameters()) {
                auto v=paren(program(c.arg,env,c.arg.type));
                if(c.arg.type is ℝ()) return "expectationCheckedReal " ~ v;
                return "expectationChecked " ~ v ~ " (fun x => " ~ castValue("x",c.arg.type,ℝ()) ~ ")";
            }
            if (kind==BuiltIn.Expectation) {
                if(checked || !onlyParameters()) throw unsupported(e);
                auto v=paren(program(c.arg,env,c.arg.type));
                if(c.arg.type is ℝ()) return "expectationReal " ~ v;
                return "expectation " ~ v ~ " (fun x => " ~ castValue("x",c.arg.type,ℝ()) ~ ")";
            }
            if(auto id=cast(Identifier)c.e) if(id.meaning) {
                if(auto fd=cast(FunctionDef)id.meaning.canonicalSource) {
                    if(fd.isSquare || !fd.body_) throw unsupported(c);
                    auto joint=jointArguments(c,jointSources);
                    string callee;
                    if(joint.length) {
                        // Different calls can supply different producers at
                        // the same type. Keep the specialized closure local.
                        if(fd in functions) throw unsupported(c);
                        auto enclosing=jointSources;
                        jointSources=joint;
                        scope(exit) jointSources=enclosing;
                        scope(exit) functions.remove(fd);
                        callee=paren(functionBody(fd));
                    } else callee=functionName(fd,c);
                    if(!fd.params.length) {
                        if(c.arg.type !is unit || !cast(TupleExp)c.arg) throw unsupported(c);
                        return callee;
                    }
                    return argument(c.arg,fd.ftype.dom,env,resultType,(v){
                        auto call="assign " ~ paren(v) ~ " " ~ callee;
                        if(cast(VectorTy)fd.ret && !fd.ret.isTupleTy && resultType.isTupleTy)
                            return materialize(call,resultType);
                        return call;
                    });
                }
            }
            if(!c.isSquare && !name && kind==BuiltIn.none)
                if(auto arrow=cast(FunTy)c.e.type)
                    return read(c.e,env,resultType,(f)=>argument(c.arg,arrow.dom,env,resultType,
                        (v)=>"applyClosure " ~ paren(f) ~ " " ~ paren(v)));
            throw unsupported(e);
        }
        if(auto b=cast(ABinaryExp)e) {
            import qsymfresh : uniformComparison;
            auto guard=uniformComparison(b);
            if(guard.op) {
                continuous=uniformGuards=true;
                string operand(Expression x) {
                    if(auto d=cast(DivExp)x) return paren(operand(d.e1) ~ " / " ~ operand(d.e2));
                    if(auto u=cast(UMinusExp)x) return "(-" ~ operand(u.e) ~ ")";
                    return constant(x);
                }
                auto args=" ." ~ guard.op ~ " " ~ text(guard.reversed) ~ " " ~
                    operand(guard.lo) ~ " " ~ operand(guard.hi) ~ " ";
                string guardTerm(string term) { return checked?"draw " ~ paren(term):term; }
                if(!guard.condition) return guardTerm("uniformGuard" ~ args ~ operand(guard.cut));
                auto cuts=guard.yes?operand(guard.yes) ~ " " ~ operand(guard.no):"1 0";
                return read(guard.condition,env,resultType,(v) =>
                    "uniformGuardChoice" ~ (checked?"Checked":"") ~ args ~ cuts ~ " " ~ paren(v));
            }
        }
        if(auto b=cast(ABinaryExp)e) if(cast(AndThenExp)e || cast(OrElseExp)e)
            return read(b.e1,env,resultType,(x){
                auto right=program(b.e2,env,Bool());
                return cast(AndThenExp)e ? branch(x,right,point("some false"))
                                         : branch(x,point("some true"),right);
            });
        if(auto b=cast(ABinaryExp)e) return read(b.e1,env,resultType,(x)=>
            read(b.e2,env,resultType,(y){
                auto ret=point(binary(b,x,y));
                if(cast(NSubExp)b) {
                    if(!checked || b.type !is ℕt()) throw unsupported(b);
                    auto test="Functions.leN.apply " ~ paren(castValue(y,b.e2.type,ℕt())) ~ " " ~
                        paren(castValue(x,b.e1.type,ℕt()));
                    return "check " ~ paren(test) ~ " <|\n" ~ ret;
                }
                if(cast(PowExp)b && isNumericTy(b.e2.type)>NumericType.ℕt && !isPositive(b.e1,true)) {
                    if(!checked || b.e2.type !is ℝ() && b.e2.type !is ℚt() && b.e2.type !is ℤt()) throw unsupported(b);
                    // Zero cannot have a negative exponent. A negative
                    // base additionally needs an integral exponent.
                    auto t=isNumericTy(b.e1.type)<=NumericType.ℤt ? ℤt() : b.e1.type;
                    auto suffix=["","","N","Z","Q","R"][isNumericTy(t)];
                    auto base=paren(castValue(x,b.e1.type,t));
                    auto expTest=b.e2.type is ℤt()?"Functions.leZ.apply (some 0) ":
                        b.e2.type is ℚt()?"Functions.leQ.apply (some 0) ":"Value.le (some ((0 : ℤ) : ℝ)) ";
                    auto valid="Value.or (nonzero" ~ suffix ~ " " ~ base ~ ") (" ~ expTest ~ paren(y) ~ ")";
                    if(b.e2.type !is ℤt()) {
                        auto zero=t is ℝ()?"(some ((0 : ℤ) : ℝ))":t is ℚt()?"(some (0 : ℚ))":"(some (0 : ℤ))";
                        // Unlike the nonzero test, 0 ≤ x stays in the
                        // natural carrier when the base is a natural.
                        auto nonnegative=isNumericTy(b.e1.type)<=NumericType.ℕt ?
                            "Functions.leN.apply (some (0 : ℕ)) " ~ paren(castValue(x,b.e1.type,ℕt())) :
                            (t is ℝ()?"Value.le":"Functions.le" ~ suffix ~ ".apply") ~ " " ~ zero ~ " " ~ base;
                        valid="Value.and " ~ paren(valid) ~ " (Value.or (" ~ nonnegative
                            ~ ") (Functions.isIntR.apply " ~ paren(castValue(y,b.e2.type,ℝ())) ~ "))";
                    }
                    return "check " ~ paren(valid) ~ " <|\n" ~ ret;
                }
                if((cast(DivExp)b || cast(IDivExp)b || cast(ModExp)b) && !isNonzero(b.e2,true)) {
                    if(!checked) throw unsupported(e);
                    auto d=isNumericTy(b.e2.type)<=NumericType.ℕt?ℤt():b.e2.type;
                    auto suffix=["","","N","Z","Q","R"][isNumericTy(d)];
                    return "check (nonzero" ~ suffix ~ " " ~ paren(castValue(y,b.e2.type,d)) ~ ") <|\n" ~ ret;
                }
                return ret;
            }));
        if(auto u=cast(UPlusExp)e) return read(u.e,env,resultType,&point);
        if(auto u=cast(UMinusExp)e) return read(u.e,env,resultType,(x)=>point(negative(u,x)));
        if(auto u=cast(UBitNotExp)e) return read(u.e,env,resultType,(x)=>point(complement(u,x)));
        if(auto u=cast(UNotExp)e) return read(u.e,env,resultType,(x)=>point("Value.not " ~ paren(x)));
        if(auto i=cast(IteExp)e) {
            if(!i.then || !i.othw || i.then.s.length!=1 || i.othw.s.length!=1) throw unsupported(i);
            // A choice of rows evaluates only the selected arm. Consume
            // its result once before extracting or forwarding the entries.
            bool rows=cast(VectorTy)resultType && rowElement(resultType);
            string arm(Expression e) {
                if(rows && cast(CatExp)e && rowElement(e.type))
                    return read(e,env,resultType,(v)=>point(widenValue(v,e.type,resultType)));
                return program(e,env,resultType);
            }
            auto selected=read(i.cond,env,resultType,(p)=>branch(p,arm(i.then.s[0]),arm(i.othw.s[0])));
            if(rows) {
                auto row=fresh();
                return sequence(selected,row,point("some " ~ row),resultType);
            }
            return selected;
        }
        throw unsupported(e);
    }
    string branch(string p,string yes,string no) {
        return "branch " ~ paren(p) ~ "\n  " ~ indent(paren(yes)) ~ "\n  " ~ indent(paren(no));
    }

    // Track the contiguous prefix while building the source inside out.
    // A different continuation (for example under a draw) starts a new
    // chain. Only the chain belonging to the entry body is exported.
    string prefixBody;
    bool[] assignmentGuards;
    string prependAssignment(string instruction, string rest, bool guarded=false) {
        if(rest !is prefixBody) assignmentGuards=null;
        assignmentGuards~=guarded;
        prefixBody=instruction ~ rest;
        return prefixBody;
    }
    string localAssignment(string v, string name, string rest) {
        return prependAssignment("assign " ~ paren(v) ~ " fun " ~ name ~ " =>\n",rest);
    }

    string bindLocal(Expression rhs, Locals env, Expression answer, string name, string rest) {
        string bind(string v) { return localAssignment(v,name,rest); }
        if(auto ann=cast(TypeAnnotationExp)rhs) if(ann.e.type.isTupleTy && ann.type.isTupleTy)
            return argument(ann.e,ann.type,env,answer,&bind);
        if(auto v=atomic(withoutIdentityAnnotations(rhs),env)) return bind(v);
        if(auto v=value(rhs,env)) return bind(v);
        return sequence(program(rhs,env,rhs.type,true),name,rest,answer);
    }

    // Nested array and record writes select a single root and evaluate
    // each subscript in order. The pending update is pure until the
    // reconstructed root is bound. A simultaneous pattern may already
    // have installed a newer version of the same root.
    bool locations;
    alias Cell=string delegate(string,Expression,Then);
    alias Address=string delegate(string,Expression,Expression,Then);
    // Keep the old read separate from the widened row reconstructed by a
    // write. An inner row may itself be a partial lookup.
    string widenedRow(string xs,Expression from,Expression to) {
        auto a=rowElement(from), b=rowElement(to);
        if(isEqual(from,to,null)) return xs;
        if(a && b)
            return "mapLocation " ~ paren(xs) ~ " (fun entry => " ~ widenedRow("entry",a,b) ~ ")";
        auto before=from.isTupleTy, after=to.isTupleTy;
        if(before && after && before.length==after.length) {
            string[] items;
            foreach(i;0..before.length) {
                visit();
                items~=widenedRow(projection(before,xs,i,true),before[i],after[i]);
            }
            return product(after,items);
        }
        return widenValue(xs,from,to);
    }
    string locate(Expression address, AAssignExp.Replacement[] changes, Locals env,
                  Expression answer, Finish next, Cell use) {
        return locateAt(address,changes,env,answer,next,(xs,from,to,store)=>use(xs,to,store));
    }
    string locateAt(Expression address, AAssignExp.Replacement[] changes, Locals env,
                    Expression answer, Finish next, Address use) {
        visit();
        if(auto a=cast(TypeAnnotationExp)address)
            return locateAt(a.e,changes,env,answer,next,use);
        if(auto id=cast(Identifier)address) {
            auto dest=id.meaning;
            foreach(change;changes)
                if(dest is change.previous || dest.isSplitFrom(change.previous)) dest=change.new_;
            if(openedArray(id.meaning)) openedArrays[dest]=storage(id.meaning);
            auto latest=dest in env;
            auto old=latest?*latest:lookup(id.meaning,env);
            auto ty=shape(typeForDecl(dest),dest);
            auto from=latest ? ty : shape(id.type,id.meaning);
            if(!old) throw unsupported(id);
            return use("some " ~ old,from,ty,(v){
                auto name=local(id.name,text("updated",++serial));
                auto inner=env.dup;
                inner[dest]=name;
                if(updating(current) && isReceiver(id,current.context)) inner[current.context]=name;
                return "assign " ~ paren(v) ~ " fun " ~ name ~ " =>\n" ~ next(inner);
            });
        }
        string slot(ITupleTy before,ITupleTy fields,string xs,size_t position,Then store) {
            return use(projection(before,xs,position),before[position],fields[position],(v){
                string[] values;
                foreach(i;0..fields.length) {
                    visit();
                    values~=i==position?v:widenedRow(projection(before,xs,i),before[i],fields[i]);
                }
                return store(product(fields,values));
            });
        }
        if(auto f=cast(FieldExp)address) {
            if(!recordOf(f.e.type)) throw unsupported(f);
            return locateAt(f.e,changes,env,answer,next,(xs,from,ty,store){
                if(!isEqual(from,ty,null)) throw unsupported(f);
                auto record=recordOf(ty);
                auto index=fieldNumber(f);
                if(!pathFamily(record).length) {
                    auto fields=recordShape(ty).isTupleTy;
                    return slot(fields,fields,xs,index,store);
                }
                return use(projectMember(ty,xs,index),f.type,f.type,(v)=>store(replaceMember(ty,xs,index,v)));
            });
        }
        auto idx=cast(IndexExp)address;
        if(!idx || hasReceiverCall(idx.a)) throw unsupported(address);
        return locateAt(idx.e,changes,env,answer,next,(xs,from,ty,store){
            // Resolving the root fixes only its outermost dimension.
            // Resolve the selected element at each subsequent descent.
            from=shape(from);
            ty=shape(ty);
            auto fields=ty.isTupleTy;
            auto widen=!isEqual(from,ty,null);
            auto before=from.isTupleTy;
            if(fields && (!before || before.length!=fields.length)) throw unsupported(idx);
            auto position=fieldIndex(idx);
            if(fields && position!=size_t.max) return slot(before,fields,xs,position,store);
            auto vec=cast(VectorTy)ty;
            auto elem=fields && vec ? vec.next : rowElement(ty);
            auto base=cast(VectorTy)from;
            auto oldElem=fields && base ? base.next : rowElement(from);
            if(!checked || !elem || !oldElem) throw unsupported(idx);
            locations=unions=true;
            auto signed=idx.a.type is ℤt();
            auto op=(fields?"locateVector":widen?"locateRowAs":"locateRow") ~ (signed?"Z ":" ");
            return read(idx.a,env,answer,(i){
                auto index=castValue(i,idx.a.type,signed?ℤt():ℕt());
                auto cell=fresh(), put=fresh();
                string rows=paren(xs);
                if(widen && !fields) rows~=" " ~ paren(widenedRow(xs,from,ty));
                string replace(string v) {
                    if(!widen || !fields) return store(put ~ " " ~ paren(v));
                    // Keep each projected value partial until the selected
                    // replacement and unchanged entries are assembled.
                    auto natural=signed?"naturalPosition " ~ paren(index):index;
                    auto z="toInt " ~ paren(natural);
                    string[] values;
                    foreach(j;0..fields.length) {
                        visit();
                        auto test=j?text("eqZ ",paren(z)," (some ",j,")"):
                            "Value.not (nonzeroZ " ~ paren(z) ~ ")";
                        auto keep=widenedRow(projection(before,xs,j,true),oldElem,elem);
                        values~="RowChoice.select " ~ paren(test) ~ " " ~ paren(v) ~ " " ~ paren(keep);
                    }
                    return store(product(fields,values));
                }
                return op ~ rows ~ " " ~ paren(index) ~ " fun " ~ cell ~ " " ~ put ~ " =>\n" ~
                    use(cell,oldElem,elem,&replace);
            });
        });
    }

    string nestedWrite(Expression target, AAssignExp.Replacement[] changes, Locals env,
                       Expression answer, Finish next, string value, Expression rhs, ABinaryExp op=null) {
        return locate(target,changes,env,answer,next,(cell,ty,store){
            if(!op) return store(widenValue(value,rhs,ty));
            auto item=fresh();
            return read(op.e2,env,answer,(v)=>
                "assign " ~ paren(binary(op,cell,v)) ~ " fun " ~ item ~ " =>\n" ~
                store(widenValue("some " ~ item,op.type,ty)));
        });
    }

    string writeIndex(IndexExp index, AAssignExp.Replacement[] changes, Locals env, Expression resultType,
                      Finish next, string replacement, Expression rhs, ABinaryExp operation=null) {
        auto id=cast(Identifier)index.e;
        if(!id) return nestedWrite(index,changes,env,resultType,next,replacement,rhs,operation);
        auto dest=id.meaning;
        foreach(change;changes)
            if(dest is change.previous || dest.isSplitFrom(change.previous)) dest=change.new_;
        if(openedArray(id.meaning)) openedArrays[dest]=storage(id.meaning);
        // Components assigned together can share one destination.
        // Read the most recent write and its carrier, while all pattern
        // values still come from the single evaluated RHS.
        auto latest=dest in env;
        auto old=latest?*latest:lookup(id.meaning,env);
        auto target=shape(typeForDecl(dest),dest);
        auto source=latest?target:shape(index.e.type,id.meaning);
        auto from=source.isTupleTy, to=target.isTupleTy;
        auto element=rowElement(source), row=rowElement(target);
        bool vector=from && to && cast(VectorTy)source && cast(VectorTy)target && from.length==to.length;
        auto position=fieldIndex(index);
        if(!old) throw unsupported(index);
        auto inner=env.dup;
        // An element write preserves the length of this row.
        if(auto n=id.meaning in rowWidths) rowWidths[dest]=*n;
        auto name=local(id.name);
        inner[dest]=name;
        string update(string cell,Expression type,Then store) {
            auto item=fresh();
            return read(operation.e2,env,resultType,(rhs)=>
                "assign " ~ paren(binary(operation,cell,rhs)) ~ " fun " ~ item ~ " =>\n" ~
                store(widenValue("some " ~ item,operation.type,type)));
        }
        // A literal slot can change the carrier of just that field.
        // Preserve every other component, including mixed-type tuples.
        if(position!=size_t.max && from && to && from.length==to.length) {
            string store(string value) {
                string[] values;
                foreach(i;0..from.length) {
                    visit();
                    values~=i==position?value:widenValue(projection(from,"some " ~ old,i),from[i],to[i]);
                }
                return "assign " ~ paren(product(to,values)) ~ " fun " ~ name ~ " =>\n" ~ next(inner);
            }
            if(!operation) return store(widenValue(replacement,rhs,to[position]));
            return update(projection(from,"some " ~ old,position),to[position],&store);
        }
        if(vector) {
            element=(cast(VectorTy)source).next;
            row=(cast(VectorTy)target).next;
            if(!isEqual(row,element,null)) throw unsupported(index);
        }
        if(!checked || !row || !element) throw unsupported(index);
        unions=true;
        auto signed=index.a.type is ℤt();
        string write(string i) {
            auto address=paren(castValue(i,index.a.type,signed?ℤt():ℕt()));
            auto op=(!operation?"write":"modify") ~ (vector?"Vector":"Row") ~ (signed?"Z ":" ");
            string setup, storage=old;
            auto cell="cell";
            if(!isEqual(row,element,null)) {
                // Widen storage only. The previous value for a compound
                // assignment still has its original element type.
                storage=fresh();
                setup="assign " ~ paren(widenValue("some " ~ old,source,target)) ~ " fun " ~ storage ~ " =>\n";
                auto natural=signed?"naturalPosition " ~ address:address;
                cell="lookupRow (some " ~ old ~ ") " ~ paren(natural);
            }
            auto value=!operation ? paren(widenValue(replacement,rhs,row)) :
                "(fun cell write =>\n  " ~ indent(update(cell,row,(v)=>"write " ~ paren(v))) ~ ")";
            auto instruction=setup ~ op ~ storage ~ " " ~ address ~ " " ~ value ~ " fun " ~ name ~ " =>\n";
            auto rest=next(inner);
            if(!setup && !operation && !signed) return prependAssignment(instruction,rest,true);
            return instruction ~ rest;
        }
        return read(index.a,env,resultType,&write);
    }

    // Each component is projected from one evaluation of the right-hand
    // side. This also preserves simultaneous assignments such as a swap.
    string pattern(Expression target, Expression ty, string value, ABinaryExp binding,
                   Locals env, Expression resultType, Finish next) {
        visit();
        if(cast(WildcardExp)target) return next(env);
        auto update=cast(AAssignExp)binding;
        if(auto ann=cast(TypeAnnotationExp)target) {
            // Strong updates take their type from the assigned component.
            if(update) return pattern(ann.e,ty,value,binding,env,resultType,next);
            return pattern(ann.e,ann.type,widenValue(value,ty,ann.type),binding,env,resultType,next);
        }
        auto changes=update?update.replacements:(cast(DefineExp)binding).replacements;
        if(auto f=cast(FieldExp)target) return storeMember(f,ty,value,binding.e2,changes,env,resultType,next);
        if(auto index=cast(IndexExp)target)
            return writeIndex(index,changes,env,resultType,next,value,ty);
        if(auto id=cast(Identifier)target) {
            auto d=id.meaning;
            foreach(change;changes)
                if(d is change.previous || d.isSplitFrom(change.previous)) d=change.new_;
            auto name=bindingName(id.name,env);
            env[d]=name;
            return "assign " ~ paren(value) ~ " fun " ~ name ~ " =>\n" ~ next(env);
        }
        auto tuple=cast(TupleExp)target;
        auto vector=cast(VectorExp)target;
        auto fields=ty.isTupleTy;
        // A split of an open row needs a fixed width on at least one side.
        // Check the shape once before projecting or changing any destination.
        if(!fields) if(auto split=cast(CatExp)target) if(auto elem=rowElement(ty)) {
            auto left=split.e1.type.isTupleTy, right=split.e2.type.isTupleTy;
            if(!checked || !left && !right) throw unsupported(split);
            rowSplits=unions=true;
            auto size="rowLength " ~ paren(value);
            auto count=text("some ",left?left.length:right.length);
            auto boundary=left?count:"Functions.subN.apply " ~ paren(size) ~ " " ~ paren(count);
            string piece(Expression part, string first, string end) {
                if(auto fixed=part.type.isTupleTy) {
                    string[] values;
                    foreach(i;0..fixed.length) {
                        visit();
                        auto item="readEntry " ~ paren(value) ~ " (addN " ~ paren(first) ~ text(" (some ",i,"))");
                        values~=widenValue(item,elem,fixed[i]);
                    }
                    return product(fixed,values);
                }
                if(!cast(ArrayTy)part.type || !isEqual(rowElement(part.type),elem,null))
                    throw unsupported(part);
                return "rowSegment " ~ paren(value) ~ " " ~ paren(first) ~
                    " (Functions.subN.apply " ~ paren(end) ~ " " ~ paren(first) ~ ")";
            }
            auto a=piece(split.e1,"some 0",boundary);
            auto b=piece(split.e2,boundary,size);
            auto fit=left && right
                ? text("eqZ (toInt (addN (some ",left.length,") (some ",right.length,"))) (toInt ",paren(size),")")
                : "Functions.leN.apply " ~ paren(count) ~ " " ~ paren(size);
            return "check " ~ paren(fit) ~ " <|\n" ~
                pattern(split.e1,split.e1.type,a,binding,env,resultType,(Locals inner)=>
                    pattern(split.e2,split.e2.type,b,binding,inner,resultType,next));
        }
        if(auto split=cast(CatExp)target) if(fields) {
            auto left=split.e1.type.isTupleTy, right=split.e2.type.isTupleTy;
            if(!left || !right || !left.length || !right.length ||
               left.length+right.length!=fields.length) throw unsupported(split);
            auto a=part(fields,value,0,left);
            auto b=part(fields,value,left.length,right);
            return pattern(split.e1,split.e1.type,a,binding,env,resultType,(Locals inner)=>
                pattern(split.e2,split.e2.type,b,binding,inner,resultType,next));
        }
        if(!tuple && !vector) throw unsupported(target);
        if(!fields) {
            auto elem=rowElement(ty);
            auto count=tuple?tuple.e.length:vector.e.length;
            if(!checked || !elem) throw unsupported(target);
            unions=true;
            if(!count)
                return "check (Value.not (nonzeroZ (toInt (rowLength " ~ paren(value) ~ ")))) <|\n" ~ next(env);
            auto fixed=vectorTy(elem,count);
            auto row=fresh();
            string[] values;
            foreach(i;0..count) {
                visit();
                values~=text("lookupRow ",paren(value)," (some ",i,")");
            }
            auto guard=text("eqZ (toInt (rowLength ",paren(value),")) (some ",count,")");
            return "check " ~ paren(guard) ~ " <|\n" ~
                "assign " ~ paren(product(fixed.isTupleTy,values)) ~ " fun " ~ row ~ " =>\n" ~
                pattern(target,fixed,"some " ~ row,binding,env,resultType,next);
        }
        auto items=tuple?tuple.e:vector.e;
        if(items.length!=fields.length) throw unsupported(target);
        string bind(size_t i,Locals inner) {
            if(i==items.length) return next(inner);
            return pattern(items[i],fields[i],projection(fields,value,i),binding,inner,resultType,
                (Locals after)=>bind(i+1,after));
        }
        return bind(0,env);
    }

    Expression assignmentValue(AAssignExp a) {
        if(isOpAssignExp(a)) {
            import ast.parser : binaryOps;
            import ast.lexer;
            import std.algorithm : endsWith;
            static foreach(op;binaryOps) static if(op.endsWith("←") && op!="←")
                if(auto upd=cast(BinaryExp!(Tok!op))a) return upd.operation;
        }
        return a.e2;
    }

    // When a parameter occurs in the result type, its argument may
    // introduce a scalar witness visible after the call. Share the
    // evaluated operand with that witness before binding the result.
    OpenExp leadingWitness(Expression e,Locals env) {
        if(auto o=cast(OpenExp)e) {
            if(o.scalar && o.witnesses.length==1 && !lookup(o.witnesses[0],env)) return o;
        } else if(auto a=cast(TypeAnnotationExp)e) return leadingWitness(a.e,env);
        else if(auto u=cast(AUnaryExp)e) return leadingWitness(u.e,env);
        else if(auto b=cast(ABinaryExp)e) return leadingWitness(b.e1,env);
        else if(auto t=cast(TupleExp)e) foreach(x;t.e) {
            if(auto o=leadingWitness(x,env)) return o;
            if(!atomic(x,env)) break;
        }
        return null;
    }

    string statements(Expression[] seq,Locals env, Expression resultType, Finish finish) {
        if (!seq.length) return finish(env);
        if(auto term=sampleJoint(seq,env,resultType,finish)) return term;
        if(auto term=observedLocal(seq,env,resultType,finish)) return term;
        auto e=seq[0];
        visit();
        string next(Locals inner) { return statements(seq[1..$],inner,resultType,finish); }
        if(auto c=cast(CommaExp)e) return statements([c.e1,c.e2],env,resultType,&next);
        if(auto b=cast(CompoundExp)e) return statements(b.s,env,resultType,&next);
        if(auto f=cast(ForgetExp)e) if(!f.val) return next(env);
        if(auto decl=cast(DatDecl)e) return declareRecord(decl,env,&next);
        if(auto c=cast(CallExp)e) if(auto method=receiverMethod(c)) {
            if(changesReceiver(method)) return methodUpdate(c,method,env,resultType,(unused,after)=>next(after));
            auto call=memberCall(c,env,c.type);
            return sequence(call,fresh(),next(env),resultType);
        }
        if(auto fd=cast(FunctionDef)e) {
            // A local function closes over the values at its declaration.
            // A later assignment introduces a new binder for the same name.
            if(fd in functions) throw unsupported(fd);
            auto name=local(fd.getName,text("local_",++serial));
            scope(exit) functions.remove(fd);
            if(fd.isSquare && !valueFamily(fd)) {
                auto inner=env.dup;
                inner[fd]=name;
                return bindTypeFunction(fd,env,resultType,name,next(inner));
            }
            auto body=functionBody(fd,env,true);
            functions[fd]=name;
            auto arrow=fd.params.length?carrier(fd.ftype.dom) ~ " → ":"";
            return "let " ~ name ~ " : " ~ arrow ~ (checked?"Checked ":"Program ") ~
                carrier(fd.ret) ~ " :=\n  " ~ indent(body) ~ "\n" ~ next(env);
        }
        if(auto r=cast(ReturnExp)e) {
            if(replay.reaching) {
                if(!r.e) return "reject";
                return effect(r.e,env,resultType,(unused,after)=>"reject");
            }
            auto writes=updating(current);
            // The entry returns the evaluated row, carrying its length
            // outside the argument's scope. Sequence this conversion just
            // as for a row selected by a conditional.
            if(!writes && r.e && cast(CatExp)forwarded(r.e) && cast(VectorTy)r.e.type &&
                    rowElement(r.e.type) && rowElement(resultType) && !hasReceiverCall(r.e))
                return read(r.e,env,resultType,(v)=>point(widenValue(v,r.e.type,resultType)));
            if(!writes && !hasReceiverCall(r.e)) return r.e?program(r.e,env,resultType):point("some ()");
            if(!r.e) return updatedAnswer("some ()",env);
            return effect(r.e,env,resultType,(v,after) {
                auto answer=widenValue(v,r.e.type,writes ? current.ret : resultType);
                return writes ? updatedAnswer(answer,after) : point(answer);
            });
        }
        if(auto a=cast(AssertExp)e) {
            if(checked && isFalse(a.e)) return "check (some false) reject";
            if(!checked) {
                if(auto lit=cast(LiteralExp)a.e) if(auto k=lit.asIntegerConstant()) if(k.get()==1)
                    return "verifyTrue (some true) " ~ paren(next(env)) ~ " rfl";
                throw unsupported(a);
            }
            return read(a.e,env,resultType,(p)=>"check " ~ paren(p) ~ " <|\n" ~ next(env));
        }
        if(auto o=cast(CObserveExp)e) {
            auto call=cast(CallExp)o.var;
            if(!call || isPreludeCall(call)!="gauss" || freshDraw(o.val))
                return observation(o,env,resultType,&next);
            auto args=cast(TupleExp)call.arg;
            if(!args || args.e.length!=2 || hasParameter(args.e[1]))
                return observation(o,env,resultType,&next);
            string realValue(Expression a) {
                if(auto id=cast(Identifier)a) if(id.type is ℝ())
                    if(auto v=lookup(id.meaning,env)) return v;
                return paren("literalReal " ~ constant(a));
            }
            // A computed observation may need a checked lookup or a
            // partial conversion. Keep that computation in the source.
            string at;
            try at=realValue(o.val);
            catch(Unsupported) { return observation(o,env,resultType,&next); }
            continuous=true;
            // Lower a computed location exactly as for gaussAt. Identifiers
            // and literal locations keep the existing direct source term.
            auto location=args.e[0];
            if(hasParameter(location) && !(cast(Identifier)location && location.type is ℝ())) {
                auto m=fresh();
                return "assign " ~ paren(realCoordinate(location,env)) ~ " fun " ~ m ~ " =>\n" ~
                    "cobserveGauss " ~ m ~ " " ~ constant(args.e[1]) ~
                    " " ~ at ~ " (_valid := of_decide_eq_true rfl) <|\n" ~ next(env);
            }
            return "cobserveGauss " ~ realValue(args.e[0]) ~ " " ~ constant(args.e[1]) ~
                " " ~ at ~ " (_valid := of_decide_eq_true rfl) <|\n" ~ next(env);
        }
        if(auto o=cast(ObserveExp)e) {
            if(isFalse(o.e)) return "observe (some false) reject";
            return read(o.e,env,resultType,(p)=>"observe " ~ paren(p) ~ " <|\n" ~ next(env));
        }
        if(auto i=cast(IteExp)e) {
            import ast.semantic_ : definitelyReturns;
            // Both arms return the same product of live locals. Use a
            // stable name order and bind the continuation just once.
            import std.algorithm : canFind, sort;
            // A write through a subscript retains the original receiver
            // at a control join, even when the checker also exposes the
            // replacement as a separate declaration.
            auto merged=receiverRoots(i,env,updating(current) ? current : null);
            auto receivers=merged.dup;
            bool join=i.then && i.othw && !definitelyReturns(i.then) && !definitelyReturns(i.othw);
            foreach(arm;[i.then,i.othw]) if(arm && arm.blscope_) foreach(d;arm.blscope_.mergedVars) {
                if(!cast(VarDecl)d.mergedInto) join=false;
                else if(!merged.canFind(d.mergedInto)) merged~=d.mergedInto;
            }
            import ast.scope_ : BlockScope;
            if(i.then) if(auto bs=cast(BlockScope)i.then.blscope_)
                foreach(w;bs.mergeWitnesses) if(!merged.canFind(w[0])) merged~=w[0];
            merged.sort!((x,y)=>x.getName<y.getName);
            bool hasReturn(Expression e) {
                if(!e || cast(FunctionDef)e || cast(LambdaExp)e) return false;
                if(cast(ReturnExp)e) return true;
                foreach(c;e.components) if(hasReturn(c)) return true;
                return false;
            }
            bool known=cast(LiteralExp)i.cond && (isTrue(i.cond) || isFalse(i.cond));
            join=join && !known && !replaysPaths && !hasReturn(i);
            // Empty state still sequences the chosen branch before the
            // common continuation. A rejection cannot reach the join.
            Expression[] types;
            if(join) foreach(d;merged) {
                auto ty=typeForDecl(d);
                if(!ty) throw unsupported(i);
                foreach(id;ty.freeIdentifiers) if(merged.canFind(id.meaning) && !isUnionWitness(id.meaning)) join=false;
                types~=ty;
            }
            auto state=join ? (types.length==1 ? types[0] : tupleTy(types)) : resultType;
            auto before=env.dup;
            string snapshots;
            if(join) foreach(d;receivers) {
                auto name=fresh();
                snapshots~="let " ~ name ~ " := " ~ env[d] ~ "\n";
                before[d]=name;
            }
            string arm(CompoundExp b) {
                if(!b) return next(env);
                // A write inside a nested branch or loop must see the split
                // storage at this arm's entry. Looking through the split at
                // each use would capture the enclosing receiver as well.
                auto entry=before;
                if(b.blscope_ && b.blscope_.splitVars.length) {
                    entry=before.dup;
                    foreach(d;b.blscope_.splitVars)
                        for(auto prev=d;prev;prev=prev.splitFrom)
                            if(auto value=prev in before) {
                                entry[d]=*value;
                                break;
                            }
                }
                return statements(b.s,entry,state,(Locals live){
                    auto after=live.dup;
                    Expression[Declaration] from;
                    Declaration[Declaration] incoming;
                    if(join) foreach(d;receivers) from[d]=typeForDecl(d);
                    if(b.blscope_) foreach(d;b.blscope_.mergedVars) {
                        auto v=lookup(d,live);
                        if(!v) continue;
                        after[d.mergedInto]=v;
                        if(join) {
                            from[d.mergedInto]=typeForDecl(d);
                            incoming[d.mergedInto]=binding(d,live);
                        }
                    }
                    if(!join) return next(after);
                    if(!merged.length) return point("some ()");
                    string[Declaration] witnesses;
                    if(auto bs=cast(BlockScope)b.blscope_) foreach(w;bs.mergeWitnesses)
                        witnesses[w[0]]=witnessValue(w[1],live);
                    string[] fields;
                    foreach(k,d;merged) {
                        if(auto witness=d in witnesses) {
                            fields~=*witness;
                            continue;
                        }
                        auto v=lookup(d,after);
                        if(!v || d !in from) throw unsupported(b);
                        fields~=widenValue(boundScalar(incoming.get(d,d),v),from[d],types[k]);
                    }
                    return point(fields.length==1 ? fields[0] : product(state.isTupleTy,fields));
                });
            }
            if(known) {
                auto p=atomic(i.cond,env);
                if(!p) throw unsupported(i.cond);
                bool taken=isTrue(i.cond);
                return "literalBranch " ~ paren(p) ~ (taken?" true ":" false ") ~
                    paren(arm(taken?i.then:i.othw)) ~ validLiteral;
            }
            auto block=read(i.cond,env,state,(p)=>branch(p,arm(i.then),arm(i.othw)));
            if(!join) return block;
            auto after=env.dup;
            string[] names;
            foreach(d;merged) {
                auto v=receivers.canFind(d)?fresh():local(d.getName);
                after[d]=v;
                names~=v;
            }
            auto name=names.length==1 ? names[0] : fresh();
            auto unpack=names.length>1 ? unpackFields(state,name,names) : null;
            return snapshots ~ sequence(block,name,unpack ~ next(after),resultType);
        }
        if(e in replay.plan.loops) return visitBody(e,env,resultType,&next);
        if(auto w=cast(WhileExp)e) return loop(w,env,resultType,&next);
        if(auto r=cast(RepeatExp)e) return counted(r,env,resultType,&next);
        if(auto f=cast(ForExp)e) return ranged(f,env,resultType,&next);
        if(auto set=cast(AAssignExp)e) if(auto index=cast(IndexExp)set.e1) {
            // A plain assignment evaluates the RHS before its subscript.
            // A compound one evaluates the subscript before the operand.
            if(auto plain=cast(AssignExp)set) {
                if(plain.witnesses.length) throw unsupported(index);
                return read(set.e2,env,resultType,(value)=>
                    writeIndex(index,set.replacements,env,resultType,&next,value,set.e2.type));
            }
            auto op=cast(ABinaryExp)assignmentValue(set);
            if(!cast(AddExp)op && !cast(MulExp)op && !cast(SubExp)op) throw unsupported(set);
            return writeIndex(index,set.replacements,env,resultType,&next,null,null,op);
        }
        auto def=cast(DefineExp)e;
        auto a=cast(AAssignExp)e;
        if(def || a) {
            Expression target=def ? def.e1 : a.e1;
            auto lhs=cast(Identifier)target;
            auto rhs=def?def.e2:a.e2;
            // A copy of the loop counter aliases an already bound value.
            // Project the natural coordinate where the alias is read, so
            // an unused binder does not introduce a partial computation.
            auto plain=cast(AssignExp)a;
            if(lhs && (def ? !def.witnesses.length : plain && !plain.witnesses.length))
                if(auto id=cast(Identifier)rhs) if(id.meaning in rowIndices) {
                    auto d=lhs.meaning;
                    if(a) foreach(change;a.replacements)
                        if(d is change.previous || d.isSplitFrom(change.previous)) d=change.new_;
                    if(d !in rowIndices && (def ? lhs.type : typeForDecl(d)) is ℕt()) {
                        auto inner=env.dup;
                        auto name=bindingName(lhs.name,env);
                        inner[d]=name;
                        rowIndices[d]=false;
                        scope(exit) rowIndices.remove(d);
                        auto body=next(inner);
                        if(rowIndices[d]) rowIndices[id.meaning]=true;
                        return "let " ~ name ~ " := " ~ lookup(id.meaning,env) ~ "\n" ~ body;
                    }
                }
            if(auto call=cast(CallExp)withoutForwarding(rhs)) if(auto o=leadingWitness(call.arg,env)) {
                auto inner=env.dup;
                auto witness=o.witnesses[0];
                auto name=local(witness.getName);
                inner[witness]=name;
                return read(o.e,env,resultType,(v)=>
                    "assign " ~ paren(v) ~ " fun " ~ name ~ " =>\n" ~ statements(seq,inner,resultType,finish));
            }
            if(hasReceiverCall(rhs)) {
                if(def ? def.witnesses.length : !cast(AssignExp)a || (cast(AssignExp)a).witnesses.length)
                    throw unsupported(e);
                return effect(rhs,env,resultType,(v,after)=>
                    pattern(target,rhs.type,v,cast(ABinaryExp)e,after.dup,resultType,&next));
            }
            if(a && cast(FieldExp)target) {
                if(isOpAssignExp(a)) {
                    auto op=cast(ABinaryExp)assignmentValue(a);
                    if(!cast(AddExp)op && !cast(MulExp)op && !cast(SubExp)op) throw unsupported(a);
                    if(!cast(Identifier)(cast(FieldExp)target).e)
                        return nestedWrite(target,a.replacements,env,resultType,&next,null,null,op);
                    auto old=memberValue(cast(FieldExp)target,env);
                    if(!old) throw unsupported(target);
                    auto item=fresh();
                    return read(op.e2,env,resultType,(v)=>
                        "assign " ~ paren(binary(op,old,v)) ~ " fun " ~ item ~ " =>\n" ~
                        pattern(target,op.type,"some " ~ item,a,env.dup,resultType,&next));
                }
                rhs=assignmentValue(a);
                return read(rhs,env,resultType,(v)=>pattern(target,rhs.type,v,a,env.dup,resultType,&next));
            }
            if(!lhs) {
                auto set=cast(AssignExp)a;
                if(def?def.witnesses.length:!set || set.witnesses.length) throw unsupported(e);
                auto pair=fresh();
                auto rest=pattern(target,rhs.type,"some " ~ pair,cast(ABinaryExp)e,env.dup,resultType,&next);
                return bindLocal(rhs,env,resultType,pair,rest);
            }
            if(a) rhs=assignmentValue(a);
            auto inner=env.dup;
            auto name=bindingName(lhs.name,env);
            auto d=lhs.meaning;
            if(a) foreach(change;a.replacements)
                if(d is change.previous || d.isSplitFrom(change.previous)) d=change.new_;
            inner[d]=name;
            if(auto literal=cast(LiteralExp)rhs) if(isNumericTy(literal.type)<=NumericType.ℕt && literal.asIntegerConstant())
                dimensions[d]=literal;
            // An immutable copy retains the width of its source declaration.
            // This includes the bound captured at the start of a for-in.
            if(auto id=cast(Identifier)rhs) if(auto width=id.meaning in dimensions)
                dimensions[d]=*width;
            if(fill.stores(rhs)) {
                openedArrays[d]=Storage.compactVector;
                return rowConstructor(rhs,(cast(VectorTy)rhs.type).next,env,resultType,(v)=>
                    localAssignment(v,name,next(inner)));
            }
            if(compactRow(rhs)) {
                openedArrays[d]=Storage.compactVector;
                if(auto comp=cast(VectorForExp)rhs) return comprehension(comp,env,resultType,name,next(inner));
                auto c=cast(CallExp)rhs;
                auto fd=rowProducer(c);
                auto callee=functionName(fd,c);
                auto rest=next(inner);
                return argument(c.arg,fd.ftype.dom,env,resultType,(v)=>
                    sequence("assign " ~ paren(v) ~ " " ~ callee,name,rest,resultType));
            }
            if(cast(ArrayTy)rhs.type || aliasesRow(rhs)) {
                auto n=shortWidth(rhs);
                if(n<=loopUnrollThreshold) {
                    rowWidths[d]=n;
                    // Opening an array introduces a natural witness for
                    // its length. It refers to the captured declaration.
                    auto assignment=cast(AssignExp)a;
                    auto witnesses=def?def.witnesses:assignment?assignment.witnesses:null;
                    if(witnesses.length && witnesses[0].vtype is ℕt()) {
                        auto witness=witnesses[0];
                        rowWidths[witness]=n;
                        // checkedArray samples its initializer once. The
                        // continuation receives an opaque row, but every
                        // successful constructor has the declared length.
                        // Keep the entire checked computation and use
                        // only its literal extent to build the range.
                        if(checked && cast(CallExp)withoutIdentityAnnotations(rhs))
                            constructorLengths[witness]=n;
                    }
                } else rowWidths.remove(d);
                auto id=cast(Identifier)withoutIdentityAnnotations(rhs);
                openedArrays[d]=id && !cast(ArrayTy)rhs.type && storage(id.meaning)==Storage.compactVector ?
                    Storage.compactVector : Storage.array;
            }
            if(def) inner[d]=openLocals(name,def.witnesses,def.opened,inner);
            else if(auto assignment=cast(AssignExp)a)
                inner[d]=openLocals(name,assignment.witnesses,assignment.opened,inner);
            auto aliasType=staticTypeValue(rhs);
            if(!aliasType && cast(TypeTy)rhs.type) {
                auto type=withoutForwarding(rhs);
                if(cast(CallExp)type) type=type.eval();
                if(auto v=cast(VectorTy)type) {
                    // The family is a Lean type. Its index is a PSI computation.
                    auto element=carrier(unfoldTypeVariables(v.next.eval()));
                    auto n=fresh();
                    auto saved=typeBinders;
                    typeBinders=saved.dup;
                    scope(exit) typeBinders=saved;
                    typeBinders[d]=name;
                    auto rest="let " ~ name ~ " := Fields " ~ n ~ " " ~ element ~ "\n" ~ next(inner);
                    return argument(v.num,ℕt(),env,resultType,(length)=>
                        "assign " ~ paren(length) ~ " fun " ~ n ~ " =>\n" ~ rest);
                }
            }
            if(auto arrow=cast(FunTy)rhs.type) if(arrow.isSquare) {
                if(checked && arrayFamily(rhs)) arrayFamilies[d]=true;
                if(auto call=cast(CallExp)rhs)
                    if(auto term=curriedRowCall(call,env,resultType,d,inner,&next)) return term;
            }
            auto rest=next(inner);
            import qsymshape : uniformTypeDomain;
            if(auto arrow=cast(FunTy)rhs.type) if(arrow.isSquare && !uniformTypeDomain(arrow))
                return bindTypeFunction(rhs,env,resultType,name,rest);
            if(aliasType) {
                auto t=unfoldTypeVariables(aliasType);
                string ty;
                if(auto v=cast(VectorTy)t)
                    ty="Option.map (fun n => Fields n " ~ carrier(v.next) ~ ") " ~ paren(witnessValue(v.num,env));
                else ty=carrier(t);
                return "let " ~ name ~ " := " ~ ty ~ "\n" ~ rest;
            }
            if(auto vec=cast(VectorTy)rhs.type) if(!vec.isTupleTy) {
                if(auto fixed=cast(VectorTy)shape(vec)) if(auto t=fixed.isTupleTy)
                    if(auto c=cast(CallExp)rhs)
                        if(auto init=fixedVector(c,fixed,t,env,resultType)) return sequence(init,name,rest,resultType);
                auto item=withoutIdentityAnnotations(withoutForwarding(rhs));
                if(auto comp=cast(VectorForExp)item) return comprehension(comp,env,resultType,name,rest);
                if(auto row=rowConstructor(item,vec.next,env,resultType,(v)=>
                    localAssignment(v,name,rest))) return row;
                if(auto c=cast(CallExp)item)
                    if(auto call=dependentTupleCall(c,env,resultType,true,name,rest)) return call;
            }
            return bindLocal(rhs,env,resultType,name,rest);
        }
        // A call used as a statement still samples its result. Discard
        // just the bound value, retaining the call's observations, failure
        // and probabilistic mass. Receiver updates were handled above.
        if(auto call=cast(CallExp)e)
            return sequence(program(call,env,call.type),fresh(),next(env),resultType);
        throw unsupported(e);
    }

    // A prior analysis pass can have weakened an unmodified value's
    // dependent type at loop entry. The zero-visit edge and a replay
    // to a query see the same value under the new declaration.
    Locals loopEntry(CompoundExp block,Locals env,out string prefix) {
        auto entry=env.dup;
        import ast.scope_ : BlockScope;
        foreach(_,d;block.blscope_.rnsymtab) if(!lookup(d,env))
            foreach(prev;d.mergedFrom) if(auto bs=cast(BlockScope)prev.scope_)
                if(bs.isLoopEntry && bs.supersededIteration && bs.parent is block.blscope_.parent && prev.splitFrom)
                    if(auto v=lookup(prev.splitFrom,env)) {
                        auto from=typeForDecl(prev.splitFrom), target=cast(UnionTy)typeForDecl(d);
                        if(target && !cast(UnionTy)from) {
                            // Save the original indices outside the loop. Inside
                            // it an update may already have changed their values.
                            auto name=fresh();
                            prefix~=packValue(from,target,env,null,
                                (ty,_,k)=>k(widenValue("some " ~ v,from,ty)),
                                (packed)=>"assign " ~ paren(packed) ~ " fun " ~ name ~ " =>\n");
                            entry[d]=name;
                        } else entry[d]=v;
                        break;
                    }
        return entry;
    }

    // Only updated locals travel around the back edge. Values read from the
    // enclosing scope remain captures, so repeated reads share a single draw.
    LoopBudget loopBudget;
    bool preferRowLoops;
    VectorFill fill;
    bool[Declaration] rowIndices;
    Declaration[Declaration] rowBounds;
    string iteration(CompoundExp block,Locals env,Expression resultType,Finish next,
                     Expression condition,string count,Declaration index=null,string rowRange=null,string runtimeCount=null,
                     bool rowKernel=false,int trips=-1,string visits=null,bool naturalCounter=false) {
        if(!block.blscope_) throw unsupported(block);
        recursive=true;
        string prefix;
        auto before=loopEntry(block,env,prefix), after=before.dup;
        Declaration[] exits, entries;
        Declaration[Declaration] guardExit;
        Expression[] types;
        string[] names, initial;
        // A loop visiting the immediate children of a recursive receiver
        // consumes its finite range before the traversal descends again.
        bool traversal=index && rowRange && traversesChildren(block,methodKernels);
        bool staged=traversal;
        foreach(d;block.blscope_.splitVars) if(auto seed=lookup(d.splitFrom,env))
            foreach(outgoing;block.blscope_.mergedVars)
                if(outgoing.getId==d.getId && !outgoing.isDerivedFrom(d)) {
                    auto ty=typeForDecl(d);
                    auto from=shape(typeForDecl(d.splitFrom),d.splitFrom);
                    if(rowKernel && storage(d.splitFrom)==Storage.compactVector) {
                        ty=shape(ty,d);
                        openedArrays[outgoing.mergedInto]=Storage.compactVector;
                    }
                    auto source=cast(VectorTy)from;
                    // An opened array has a vector type but still travels
                    // through an ordinary range as its original array.
                    if(index && rowRange && !rowKernel && (source && !source.isTupleTy || storage(d.splitFrom)==Storage.compactVector))
                        staged=true;
                    // A packed result can keep its length witness from the
                    // entry row. Do not shadow it when unpacking loop state.
                    auto name=cast(UnionTy)resultType ? bindingName(d.getName,env) : local(d.getName);
                    before[d.splitFrom]=before[d]=name;
                    after[outgoing.mergedInto]=name;
                    guardExit[d]=outgoing.mergedInto;
                    entries~=d.splitFrom;
                    exits~=outgoing;
                    types~=ty;
                    names~=name;
                    initial~=widenValue("some " ~ seed,from,ty);
                    break;
                }
        // A receiver can be mutated even when it is not split by the
        // checker. In that case the same declaration labels both edges.
        import std.algorithm : canFind;
        auto method=updating(current) ? current : null;
        foreach(d;receiverRoots(block,env,method) ~ receiverRoots(condition,env,method)) if(!entries.canFind(d)) {
            auto name=local(d.getName);
            before[d]=after[d]=name;
            guardExit[d]=d;
            entries~=d;
            exits~=d;
            names~=name;
            types~=shape(typeForDecl(d),d);
            initial~="some " ~ env[d];
        }
        // A runtime repeat or one nested in a loop step retains a recursive counter.
        // The exit resumes the outer continuation with all updated values.
        bool nested=(runtimeCount || loopBudget.nested && count) && !index;
        string remaining, resume;
        if(nested) {
            if(naturalCounter && (repeatLayout==RepeatLayout.absent || repeatLayout==RepeatLayout.natural)) {
                repeatLayout=RepeatLayout.natural;
                runtimeCount=counterSlot ~ paren(runtimeCount);
            } else repeatLayout=RepeatLayout.other;
            remaining=fresh();
            resume=fresh();
            names=remaining~names;
            initial=(runtimeCount ? runtimeCount : "some (" ~ count ~ " : ℕ)")~initial;
            types=ℕt()~types;
        }
        // A loop with no live locals is a kernel over the unit state.
        // In a runtime range the integer index precedes the carried
        // variables in the product. Keep even a singleton suffix packed.
        bool indexed=index && !count;
        // Returning a vector built from a carried row uses the same
        // recursive range even when both endpoints are literals.
        if(index && rowRange && cast(VectorTy)resultType)
            foreach(t;types) if(cast(ArrayTy)t) indexed=true;
        // A finite half-open range carries its signed position alongside
        // its locals. Project a natural index where it is read, including
        // under closures or on paths that return early.
        bool signedSteps=visits && !staged && !indexed;
        bool counter=indexed || signedSteps;
        auto single=types.length==1 && !staged && !counter;
        auto state=single ? types[0] : tupleTy(types);
        string pack(string[] values) {
            if(!values.length) return "some ()";
            return single ? values[0] : product(state.isTupleTy,values);
        }
        auto name=single ? names[0] : names.length ? fresh() : "_";
        auto param=paren(name ~ " : " ~ carrier(state));
        auto unpack=names.length>1 || staged || counter && names.length ? unpackFields(state,name,names):null;
        if(index) before[index]=local(index.getName);
        // A runtime loop carries a signed counter. Project its natural
        // value at reads, just as in a comprehension over a runtime range.
        bool project=(staged || counter) && isNumericTy(typeForDecl(index))==NumericType.ℕt;
        if(project) rowIndices[index]=false;
        scope(exit) if(project) rowIndices.remove(index);
        string resumeWith(Locals live) {
            string[] values;
            if(nested) values~="Functions.subN.apply (some " ~ remaining ~ ") (some 1)";
            foreach(i,d;exits) {
                auto v=lookup(d,live);
                if(!v) throw unsupported(block);
                auto from=typeForDecl(d);
                if(rowKernel && storage(d)==Storage.compactVector) from=shape(from,d);
                values~=widenValue(boundScalar(binding(d,live),v),from,types[i+nested]);
            }
            if(counter && !names.length) return "again";
            if(nested) return "assign " ~ paren(pack(values)) ~ " " ~ resume;
            if(single && isEqual(typeForDecl(exits[0]),types[0],null))
                return "again " ~ lookup(exits[0],live);
            return "assign " ~ paren(pack(values)) ~ " again";
        }
        string runBody(Locals entry) {
            auto outer=loopBudget;
            loopBudget=outer.body(staged || indexed || nested ? -1 : trips);
            scope(exit) loopBudget=outer;
            return statements(block.s,entry,resultType,&resumeWith);
        }
        if(condition && hasReceiverCall(condition)) {
            // The last (false) test also executes. Thread the receiver
            // state into the chosen continuation before resuming the loop.
            auto test=effect(condition,before,resultType,(v,live){
                auto done=after.dup;
                foreach(d,outgoing;guardExit) done[outgoing]=lookup(d,live);
                return branch(v,runBody(live),next(done));
            });
            return prefix ~ "assign " ~ paren(pack(initial)) ~ " <|\nrecursiveAt fun again " ~ param ~
                " =>\n  " ~ indent(unpack ~ test);
        }
        auto body=runBody(before);
        if(nested) {
            auto step=branch("Value.not (nonzeroZ (toInt (some " ~ remaining ~ ")))",next(after),body);
            return prefix ~ "assign " ~ paren(pack(initial)) ~ " <|\nrecursiveAt fun " ~ resume ~ " " ~ param ~
                " =>\n  " ~ indent(unpack ~ step);
        }
        string head;
        if(condition) {
            auto cond=atomic(condition,before);
            if(!cond) cond=value(condition,before);
            auto op=cond?"whileTest":checked?"whileChecked":resultType is ℝ()?"whileLoopR":"whileLoop";
            if(explicitKernel && (op=="whileTest" || op=="whileLoop"))
                op=cond?"testWith complete":"loopWith complete";
            if(!cond) cond=program(condition,before,Bool());
            head=op ~ " (fun " ~ param ~ " =>\n    " ~ indent(indent(unpack ~ cond)) ~ ")\n  (fun " ~ name;
        } else if(index) {
            if(staged || (project && rowIndices[index])) unions=true;
            if(signedSteps) fixedComprehensions=true;
            else if(!indexed && !staged) ranges=true;
            auto projectIndex=project && rowIndices[index]?"id":rangeIndex(typeForDecl(index));
            if(counter && !names.length)
                return prefix ~ (signedSteps?"forStepCounter " ~ visits:"forCounter " ~ rowRange) ~ " " ~ projectIndex ~ " (fun " ~ before[index] ~
                    " again =>\n  " ~ indent(body) ~ ")\n  " ~ indent(paren(next(after)));
            // Include the signed counter in the tuple's homogeneous
            // suffix exactly when all carried values are integers.
            bool homogeneous=counter;
            foreach(t;types) if(t !is ℤt()) homogeneous=false;
            // The source packs the initial locals before the counter.
            // qsym packs the counter first. A numeric widening of the
            // locals is total but requires a proof to commute these binds.
            if(indexed && !staged) foreach(i,d;entries) {
                auto from=isNumericTy(typeForDecl(d)), to=isNumericTy(types[i]);
                if(from>=NumericType.ℕt && from<to) {
                    promotedState=true;
                    if(!homogeneous) promotedField=true;
                }
            }
            auto bounded=traversal && !checked && resultType is ℝ() ? "forRowsReal " : "forRows ";
            auto op=signedSteps?(homogeneous?"forStepsInts ":"forSteps ") ~ visits:staged?bounded ~ rowRange:indexed?
                (homogeneous?"forUntilInts ":"forUntil ") ~ rowRange:"forRange " ~ count;
            if(staged || counter) op~=" " ~ projectIndex;
            head=op ~ " (fun " ~ before[index] ~ " " ~ param;
        } else {
            // A natural counter joins an all-natural tuple. Otherwise
            // the original state is its right-hand field.
            bool homogeneous = true;
            foreach(t;types) if(t !is ℕt()) homogeneous=false;
            auto layout=homogeneous ? RepeatLayout.other : single ? RepeatLayout.single : RepeatLayout.pair;
            if(repeatLayout==RepeatLayout.absent) repeatLayout=layout;
            else if(repeatLayout!=layout) repeatLayout=RepeatLayout.other;
            head="repeatLoop " ~ count ~ " (fun " ~ param;
        }
        // Finite nested steps can pack the initial counter and the
        // partial locals together, including any numeric promotions.
        auto init=paren(pack(initial));
        if(!signedSteps) {
            prefix~="assign " ~ init ~ " fun initial =>\n";
            init="initial";
        }
        return prefix ~ head ~ " again =>\n    " ~ indent(indent(unpack ~ body)) ~ ")\n  " ~ init ~ " (fun " ~ name ~
            " =>\n    " ~ indent(indent(unpack ~ next(after))) ~ ")";
    }

    string counted(RepeatExp r,Locals env,Expression resultType,Finish next) {
        auto bound=cast(LiteralExp)r.num;
        string name;
        if(auto id=cast(Identifier)r.num) if(id.type is ℕt()) {
            name=lookup(id.meaning,env);
            bound=name?dimensions.get(id.meaning,null):cast(LiteralExp)id.getInitializer();
        }
        if(!bound) {
            countedLoop=true;
            // Evaluate the bound once, before any visit, even when the
            // body exits early or modifies a variable used by the bound.
            return read(r.num,env,resultType,(v){
                auto initial=r.num.type is ℕt()?v:"Option.map Int.toNat " ~ paren(castValue(v,r.num.type,ℤt()));
                return iteration(r.bdy,env,resultType,next,null,null,null,null,initial,false,-1,null,r.num.type is ℕt());
            });
        }
        auto count=bound.asIntegerConstant();
        if(!count || count.get()<0) throw unsupported(r);
        countedLoop |= count.get()>0;
        string visits(string n) {
            auto kernel=count.get()>loopUnrollThreshold ||
                preferRowLoops && !loopBudget.nested && keepBranchingLoop(r.bdy,cast(int)count.get());
            auto initial=kernel ? "some (" ~ n ~ " : ℕ)" : null;
            import std.conv : to;
            return iteration(r.bdy,env,resultType,next,null,n,null,null,initial,false,
                initial ? -1 : count.get().to!int,null,initial.length != 0);
        }
        // A global literal contributes a known width but is still read
        // through its source declaration.
        if(!name && bound !is r.num) {
            auto n=fresh();
            return read(r.num,env,resultType,(v)=>"assign " ~ paren(v) ~ " fun " ~ n ~ " =>\n" ~ visits(n));
        }
        return visits(name?name:text(count.get()));
    }

    string ranged(ForExp f,Locals env,Expression resultType,Finish next) {
        auto r=f.aggr.isRange;
        if(!r || !f.loopVar) throw unsupported(f);
        bool runtime;
        string bound(Expression e) {
            if(auto id=cast(Identifier)e) if(id.meaning in dimensions || !loopBudget.nested && id.meaning in rowWidths)
                if(auto name=lookup(id.meaning,env)) {
                    if(auto n=id.meaning in constructorLengths) return text(*n);
                    if(id.type is ℕt()) return "(Int.ofNat " ~ name ~ ")";
                    if(id.type is ℤt()) return name;
                }
            if(auto id=cast(Identifier)e) if(auto n=cast(LiteralExp)id.getInitializer())
                if(n.asIntegerConstant()) return constant(n);
            auto operand=e;
            if(auto n=cast(UMinusExp)e) operand=n.e;
            if(!isNumericTy(e.type) || isNumericTy(e.type)>NumericType.ℤt) throw unsupported(e);
            if(!cast(LiteralExp)operand) {
                runtime=true;
                return null;
            }
            return constant(e);
        }
        auto bounds=interval(r,&bound);
        auto index=rangeIndex(typeForDecl(f.loopVar));
        auto halfOpen=!r.step && !r.leftExclusive && r.rightExclusive;
        // A captured bound may be a short range even if its expression
        // (e.g. a difference of dimensions) must be read at runtime.
        auto trips=shortRangeCount(r,(Expression e,out size_t n) {
            import std.conv : to;
            if(auto id=cast(Identifier)e) {
                if(auto width=id.meaning in dimensions) e=*width;
                else if(auto width=id.meaning in rowWidths) {
                    n=*width;
                    return true;
                } else if(auto literal=cast(LiteralExp)id.getInitializer()) e=literal;
            }
            auto k=e.asIntegerConstant();
            if(!k || k.get()<0 || k.get()>size_t.max) return false;
            n=k.get().to!size_t;
            return true;
        });
        bool rowKernel=preferRowLoops && !loopBudget.nested &&
            (keepRowLoop(f,resultType,trips) || halfOpen && keepBranchingLoop(f.bdy,trips));
        bool finite=loopBudget.admits(trips) && !rowKernel;
        bool computed=runtime && halfOpen && finite;
        if(halfOpen && !finite) runtime=true;
        if(runtime && !halfOpen) throw unsupported(f);
        if(runtime && !checked) if(auto hi=cast(FieldExp)r.right)
            if(hi.f.name=="length" && !hi.f.meaning) if(auto xs=cast(Identifier)hi.e)
                if(auto lo=r.left.asIntegerConstant(true)) if(lo.get()>=0)
                    rowBounds[f.loopVar]=xs.meaning;
        scope(exit) rowBounds.remove(f.loopVar);
        auto count=runtime?null:bounds ~ " " ~ index;
        if(!halfOpen) return iteration(f.bdy,env,resultType,next,null,count,f.loopVar,null,null,false,trips);
        // Evaluate computed endpoints once, in order, before the loop.
        return read(r.left,env,resultType,(lo)=>read(r.right,env,resultType,(hi) {
            auto left=paren(castValue(lo,r.left.type,ℤt()));
            auto right=paren(castValue(hi,r.right.type,ℤt()));
            if(computed) {
                computedRange=true;
                auto a=fresh(), b=fresh();
                count="(range " ~ a ~ " " ~ b ~ " (_nonzero := of_decide_eq_true rfl)) " ~ index;
                return "assign " ~ left ~ " fun " ~ a ~ " =>\nassign " ~ right ~ " fun " ~ b ~ " =>\n" ~
                    iteration(f.bdy,env,resultType,next,null,count,f.loopVar,left ~ " " ~ right,null,false,trips);
            }
            auto visits=count ? bounds ~ " " ~ left : null;
            return iteration(f.bdy,env,resultType,next,null,count,f.loopVar,left ~ " " ~ right,null,rowKernel,trips,visits);
        }));
    }

    string loop(WhileExp w,Locals env,Expression resultType,Finish next) {
        return iteration(w.bdy,env,resultType,next,w.cond,null);
    }

    // The source and both bounds are part of one checked slice. Its
    // failure carrier is the row, even if its caller returns a scalar.
    string sliceProgram(SliceExp slice,Expression wanted,Locals env,Expression answer,Then next=null) {
        slices=unions=true;
        auto d=read(slice.e,env,wanted,(xs)=>read(slice.l,env,wanted,(start)=>read(slice.r,env,wanted,(end) {
            auto first=widenValue(start,slice.l.type,ℤt());
            auto last=widenValue(end,slice.r.type,ℤt());
            auto type=shape(slice.e.type);
            auto vec=cast(VectorTy)type;
            string run;
            if(vec && vec.isTupleTy && !aliasesRow(slice.e)) {
                auto castItem=widenValue("entry",vec.next,rowElement(wanted));
                run="checkedVectorSlice " ~ paren(xs) ~ " (fun entry => " ~ castItem ~ ")";
            } else run="checkedSlice " ~ paren(castValue(xs,type,wanted));
            run~=" " ~ paren(first) ~ " " ~ paren(last);
            return run;
        })));
        if(!next) return d;
        auto name=fresh();
        return sequence(d,name,next("some " ~ name),answer);
    }

    // Application evaluates arguments once, left to right. If the formal
    // product widens the fields, convert each at the point of packing.
    string argument(Expression e,Expression wanted,Locals env,Expression answer,Then next) {
        wanted=shape(wanted);
        if(auto l=cast(LetExp)e) if(auto src=l.isForward(true))
            return argument(src,wanted,env,answer,next);
        if(auto element=rowElement(wanted)) {
            if(auto id=cast(Identifier)e) if(storage(id.meaning)==Storage.compactVector)
                return next(widenValue(atomic(e,env),shape(e.type,id.meaning),wanted));
            if(auto call=readProducer(e,env,answer,next,wanted)) return call;
            // Pass the collected row to the callee in the collector's
            // continuation, as for a local row binding.
            if(auto comp=cast(VectorForExp)e) if(comp.fe.aggr.isRange &&
                (rowElement(e.type) || compactRow(comp)) && isEqual(comp.fd.ret,element,null)) {
                auto row=fresh();
                return comprehension(comp,env,answer,row,next("some " ~ row));
            }
        }
        if(auto slice=cast(SliceExp)e) if(checked && rowElement(wanted) && !slice.type.isTupleTy) {
            return sliceProgram(slice,wanted,env,answer,next);
        }
        if(auto u=cast(UnionTy)wanted) if(!cast(UnionTy)e.type)
            return packedArgument(e,u,env,answer,next);
        if(auto a=cast(ArrayTy)wanted) if(!cast(CallExp)e || !e.type.isTupleTy)
            if(auto row=rowValue(e,a.next,env,answer,next)) return row;
        if(auto row=refinedRow(e,wanted,env,answer,next)) return row;
        if(auto t=cast(TupleExp)e) if(t.e.length && wanted.isTupleTy) {
            // An unchanged tuple with computed fields is itself a computation.
            // Its checked result is consumed once before entering the function.
            if(isEqual(e.type,wanted,null))
                foreach(x;t.e) if(!atomic(x,env)) return read(e,env,answer,next);
            auto fields=wanted.isTupleTy;
            if(!fields || fields.length!=t.e.length) throw unsupported(e);
            string collect(size_t i,string[] xs) {
                if(i==fields.length) return next(product(fields,xs));
                return argument(t.e[i],fields[i],env,answer,(v)=>collect(i+1,xs~v));
            }
            return collect(0,null);
        }
        return read(e,env,answer,(v)=>next(widenValue(v,e.type,wanted)));
    }

    // Each query denotes the law of its argument over every path reaching
    // that point. Bind the prefix once in Lean so the argument and its
    // continuation share exactly the same PSI declarations and guards.
    string[CallExp] summaries;

    // During a bounded query replay a syntactic site can occur more than
    // once. The ordinal path belongs to the visit, not to the sampled
    // environment. Summaries are shared at the enclosing function entry.
    import qsymqueries : VisitPlan;
    private struct Replay {
        VisitPlan plan;
        Locals entry;
        string[immutable(size_t)[]][CallExp] saved;
        string definitions;
        bool reaching;
    }
    private Replay replay;

    // Sampling the joint keeps the method result. The actual path also
    // commits the updated receiver (see effect in qsymleanrecords).
    string queryArgument(CallExp q,Locals env,Expression ty) {
        if(!hasReceiverCall(q.arg)) return program(q.arg,env,ty);
        return effect(q.arg,env,ty,(v,after)=>point(widenValue(v,q.arg.type,ty)));
    }

    string visitSummary(CallExp q) {
        if(auto summary=q in summaries) return *summary;
        if(!replay.plan.loops.length && !replay.plan.branching) return null;
        auto k=isBuiltInCall(q);
        if(k!=BuiltIn.Expectation && k!=BuiltIn.Marginal) return null;
        auto path=replay.plan.path.idup;
        if(auto sites=q in replay.saved) if(auto name=path in *sites) return *name;
        auto mean=k==BuiltIn.Expectation;
        auto ty=mean?ℝ():q.arg.type;
        bool contains(Expression e) {
            if(e is q) return true;
            if(!e || cast(LambdaExp)e || cast(FunctionDef)e) return false;
            foreach(c;e.components) if(contains(c)) return true;
            return false;
        }
        string reach(Expression e, Locals env) {
            if(auto b=cast(CompoundExp)e) {
                foreach(i,s;b.s) if(contains(s))
                    return statements(b.s[0..i],env,ty,(Locals live)=>reach(s,live));
            }
            if(auto plan=e in replay.plan.loops)
                return visitBody(e,env,ty,(Locals live)=>reach(plan.body,live),path[replay.plan.path.length]);
            if(auto i=cast(IteExp)e) {
                if(contains(i.cond)) throw unsupported(i);
                auto left=contains(i.then);
                return effect(i.cond,env,ty,(v,after) {
                    auto hit=reach(left?i.then:i.othw,after);
                    return branch(v,left?hit:"reject",left?"reject":hit);
                });
            }
            if(auto a=cast(DefineExp)e) e=a.e2;
            else if(auto a=cast(AAssignExp)e) e=assignmentValue(a);
            else if(auto r=cast(ReturnExp)e) e=r.e;
            if(withoutForwarding(e) is q) return queryArgument(q,env,ty);
            // A query may be an operand. Evaluate the preceding operands
            // on the reaching path, including short-circuit conditions.
            Expression[] parts;
            if(auto b=cast(ABinaryExp)e) parts=[b.e1,b.e2];
            else if(auto t=cast(TupleExp)e) parts=t.e;
            else if(auto v=cast(VectorExp)e) parts=v.e;
            else if(auto a=cast(TypeAnnotationExp)e) return reach(a.e,env);
            else if(auto u=cast(AUnaryExp)e) return reach(u.e,env);
            else if(auto i=cast(IndexExp)e) parts=[i.e,i.a];
            string operand(size_t i,Locals live) {
                if(i==parts.length) throw unsupported(e);
                if(contains(parts[i])) return reach(parts[i],live);
                return effect(parts[i],live,ty,(v,after){
                    auto rest=operand(i+1,after);
                    if(cast(AndThenExp)e) return branch(v,rest,"reject");
                    if(cast(OrElseExp)e) return branch(v,"reject",rest);
                    return rest;
                });
            }
            return operand(0,env);
        }
        auto old=replay.reaching;
        auto outer=replay.plan.path;
        replay.reaching=true;
        replay.plan.path=null;
        scope(exit) { replay.reaching=old; replay.plan.path=outer; }
        auto joint=reach(current.body_,replay.entry);
        auto name=text("visit",++serial);
        auto op=mean?(checked?"checkedMean":"mean"):"normalizedLaw";
        // Indexed prefixes are compared by conversion. Preserve the
        // existing shared-visit proof for repeat-only schedules.
        if(path.length && !replay.plan.hasRange) queryVisits=true;
        replay.definitions~="let " ~ name ~ " := " ~ op ~ " <|\n  " ~ indent(joint) ~ "\n";
        return replay.saved[q][path]=name;
    }

    string visitBody(Expression r,Locals env,Expression resultType,Finish next,size_t stop=size_t.max) {
        auto plan=replay.plan.loops[r];
        auto block=plan.body;
        string prefix;
        auto entry=loopEntry(block,env,prefix);
        // At the first visit a value can widen, including the empty
        // vector that becomes a row. Bind its conversion once, just
        // before the first visit or the zero-trip exit.
        foreach(d;block.blscope_.splitVars) if(auto seed=lookup(d.splitFrom,entry)) {
            auto from=shape(typeForDecl(d.splitFrom),d.splitFrom);
            auto to=shape(typeForDecl(d),d);
            if(from !is to) {
                auto name=fresh();
                auto value=widenValue("some " ~ seed,from,to);
                prefix~="assign " ~ paren(value) ~ " fun " ~ name ~ " =>\n";
                entry[d.splitFrom]=name;
            }
        }
        auto outer=replay.plan.path;
        auto n=plan.count;
        string step(size_t i,Locals before) {
            auto saved=replay.plan.path;
            scope(exit) replay.plan.path=saved;
            auto here=before.dup;
            foreach(d;block.blscope_.splitVars) if(auto value=lookup(d.splitFrom,before)) {
                here[d]=value;
                if(i==n) foreach(out_;block.blscope_.mergedVars)
                    if(out_.getId==d.getId && !out_.isDerivedFrom(d)) here[out_.mergedInto]=value;
            }
            if(i==n) {
                replay.plan.path=outer;
                return next(here);
            }
            replay.plan.path=outer~i;
            if(plan.index) here[plan.index]=plan.values[i];
            if(i==stop) return next(here);
            return statements(block.s,here,resultType,(Locals live) {
                auto back=before.dup;
                foreach(d,old;before) if(auto v=d in live) back[d]=*v;
                foreach(d;block.blscope_.splitVars) foreach(out_;block.blscope_.mergedVars)
                    if(out_.getId==d.getId && !out_.isDerivedFrom(d))
                        if(auto value=lookup(out_,live)) back[d.splitFrom]=value;
                return step(i+1,back);
            });
        }
        return prefix ~ step(0,entry);
    }

    // If the result is not real, the joint for a local expectation and
    // its continuation have different bind operators. Replay the prefix
    // as a real program. A one-visit repeat introduces a scope but no
    // additional visits, so the joint still has one value per path.
    string localMeans(Expression[] seq,Locals initial,Expression resultType,Finish finish) {
        alias Prefix=string delegate(Finish);
        CallExp[] queries;
        scope(exit) foreach(q;queries) summaries.remove(q);
        string definitions;
        void scan(Expression[] body,Prefix enter) {
            foreach(i,e;body) {
                string prefix(Finish visit) {
                    return enter((Locals env)=>statements(body[0..i],env,ℝ(),visit));
                }
                if(auto block=cast(CompoundExp)e) scan(block.s,&prefix);
                if(auto r=cast(RepeatExp)e) if(auto lit=cast(LiteralExp)r.num)
                    if(auto n=lit.asIntegerConstant()) if(n.get()==1)
                        scan(r.bdy.s,(Finish visit)=>prefix((Locals env){
                            string setup;
                            auto live=loopEntry(r.bdy,env,setup);
                            return setup ~ visit(live);
                        }));
                Expression rhs;
                if(auto d=cast(DefineExp)e) rhs=d.e2;
                else if(auto a=cast(AssignExp)e) rhs=a.e2;
                if(!rhs) continue;
                auto q=cast(CallExp)withoutForwarding(rhs);
                if(!q || isBuiltInCall(q)!=BuiltIn.Expectation) continue;
                auto name=text("summary",++serial);
                auto joint=prefix((Locals env)=>queryArgument(q,env,ℝ()));
                definitions~="let " ~ name ~ " := mean <|\n  " ~ indent(joint) ~ "\n";
                summaries[q]=name;
                queries~=q;
            }
        }
        scan(seq,(Finish visit)=>visit(initial));
        if(!queries.length) return null;
        return definitions ~ statements(seq,initial,resultType,finish);
    }

    // A query inside a strict expression sees the effects of earlier
    // operands. Short-circuit operators reach the right operand on just
    // one branch. Replay that path for its law, and keep the ordinary
    // evaluation of every operand in the continuation.
    string operandQueries(Expression e, Expression[] seq, size_t pos, Locals initial,
                          Expression resultType, Finish finish) {
        alias Prefix=string delegate(Expression,Finish);
        CallExp[] sites;
        scope(exit) foreach(q;sites) summaries.remove(q);
        string definitions;
        void scan(Expression x, Prefix enter) {
            if(auto q=cast(CallExp)x) {
                auto kind=isBuiltInCall(q);
                if(kind!=BuiltIn.Expectation && kind!=BuiltIn.Marginal || q in summaries) return;
                auto mean=kind==BuiltIn.Expectation;
                auto ty=mean?ℝ():q.arg.type;
                auto joint=enter(ty,(Locals env)=>queryArgument(q,env,ty));
                auto name=text("summary",++serial);
                auto op=mean?(checked?"checkedMean":"mean"):"normalizedLaw";
                definitions~="let " ~ name ~ " := " ~ op ~ " <|\n  " ~ indent(joint) ~ "\n";
                summaries[q]=name;
                sites~=q;
                return;
            }
            if(auto a=cast(TypeAnnotationExp)x) return scan(a.e,enter);
            if(auto u=cast(AUnaryExp)x) return scan(u.e,enter);
            Expression[] operands;
            if(auto b=cast(ABinaryExp)x) operands=[b.e1,b.e2];
            else if(auto t=cast(TupleExp)x) operands=t.e;
            else if(auto v=cast(VectorExp)x) operands=v.e;
            else if(auto i=cast(IndexExp)x) operands=[i.e,i.a];
            foreach(i,operand;operands) {
                string prefix(Expression ty,Finish reached) {
                    return enter(ty,(Locals env){
                        string step(size_t j) {
                            if(j==i) return reached(env);
                            return read(operands[j],env,ty,(value){
                                auto rest=step(j+1);
                                if(cast(AndThenExp)x) return branch(value,rest,"reject");
                                if(cast(OrElseExp)x) return branch(value,"reject",rest);
                                return rest;
                            });
                        }
                        return step(0);
                    });
                }
                scan(operand,&prefix);
            }
        }
        scan(e,(Expression ty,Finish reached)=>queryScope(seq[0..pos],initial,ty,reached));
        if(!sites.length) return null;
        return definitions ~ queryScope(seq,initial,resultType,finish);
    }

    string queryScope(Expression[] seq, Locals initial, Expression resultType, Finish finish) {
        if(!checked && resultType !is ℝ())
            if(auto term=localMeans(seq,initial,resultType,finish)) return term;
        // A later query may depend on results of earlier queries. Interpret
        // the whole prefix in the earlier query's continuation so the same
        // lexical binders are used when computing the joint and body.
        foreach_reverse(i,s;seq) {
            while(auto block=cast(CompoundExp)s) {
                if(!block.s.length) break;
                s=block.s[0];
            }
            Expression e;
            if(auto def=cast(DefineExp)s) e=def.e2;
            else if(auto r=cast(ReturnExp)s) e=r.e;
            if(!e) continue;
            CallExp query;
            // Passing the result as the sole argument of a prelude call
            // introduces no effects before the query is reached.
            for(;;) {
                if(auto l=cast(LetExp)e) if(auto f=l.isForward(true)) { e=f; continue; }
                if(auto a=cast(TypeAnnotationExp)e) { e=a.e; continue; }
                auto c=cast(CallExp)e;
                if(!c) break;
                if(isBuiltInCall(c)==BuiltIn.Marginal || isBuiltInCall(c)==BuiltIn.Expectation) { query=c; break; }
                import ast.semantic_ : isPreludeSymbol;
                auto inst=cast(CallExp)c.e;
                if(!isPreludeCall(c) && !(inst && inst.isSquare && isPreludeSymbol(cast(Identifier)inst.e))) break;
                e=c.arg;
            }
            if(!query) {
                // Only the first statement of each enclosing block was
                // entered above. Its operands have the same execution
                // prefix as the block, including for a split declaration.
                if(auto body=operandQueries(e,seq,i,initial,resultType,finish)) return body;
                continue;
            }
            auto mean=isBuiltInCall(query)==BuiltIn.Expectation;
            // The unchecked real kernel has a specialized continuous bind.
            // Its expectation can feed any continuation returning a real.
            if(!checked && (!mean || resultType !is ℝ())) continue;
            auto ty=mean ? ℝ() : query.arg.type;
            auto callback=text("query",++serial);
            auto visit=queryScope(seq[0..i],initial,ty,(Locals env) {
                auto joint=queryArgument(query,env,ty);
                auto v=text("summary",++serial);
                summaries[query]=v;
                scope(exit) summaries.remove(query);
                auto rest=statements(seq[i..$],env,resultType,finish);
                return callback ~ " " ~ paren(joint) ~ " fun " ~ v ~ " =>\n" ~ rest;
            });
            if(!checked) return "expectationAt fun " ~ callback ~ " =>\n  " ~ indent(visit);
            auto op=mean ? "meanAtChecked" : "queryAtChecked (α := " ~ carrier(ty) ~ ") normalizedLaw";
            return op ~ " fun _ " ~ callback ~ " =>\n  " ~ indent(visit);
        }
        return statements(seq,initial,resultType,finish);
    }

    // Evaluating a query replays the paths that reach it. In that scope
    // keep the continuation on each path instead of joining through a
    // separate draw of the live locals. Nested functions have their own
    // query scopes.
    bool replaysPaths;
    bool needsReplay(Expression e) {
        if(!e || cast(FunctionDef)e || cast(LambdaExp)e) return false;
        if(auto c=cast(CallExp)e) {
            auto kind=isBuiltInCall(c);
            if(kind==BuiltIn.Expectation || kind==BuiltIn.Marginal) return true;
        }
        foreach(x;e.components) if(needsReplay(x)) return true;
        return false;
    }

    // Natural witnesses and the type codes of a uniform family have
    // ordinary closure carriers. Other type abstractions use Lean families.
    bool valueFamily(FunctionDef fd) {
        import qsymshape : uniformTypeFamily;
        if(uniformTypeFamily(fd)) return true;
        if(!fd.isSquare || !fd.params.length) return false;
        foreach(p;fd.params) if(p.vtype !is ℕt()) return false;
        return true;
    }

    string functionBody(FunctionDef fd, Locals captures=null, bool localDefinition=false,
                        FunctionDef indices=null, Expression state=null, Expression output=null) {
        if(!fd.body_ || fd.isSquare && fd !in typeInstances && !valueFamily(fd)) throw unsupported(fd);
        // A nested value lambda can close over its type parameters.
        if(fd.context && !localDefinition && (!typeBinders.length || fd.context.vtype !is contextTy(true))) throw unsupported(fd);
        auto previous=current;
        current=fd;
        scope(exit) current=previous;
        auto enclosing=replay;
        replay=Replay.init;
        scope(exit) replay=enclosing;
        auto prior=replaysPaths;
        replaysPaths=needsReplay(fd.body_);
        scope(exit) replaysPaths=prior;
        active~=fd;
        scope(exit) active=active[0..$-1];
        functions[fd]="self";
        Locals initial=captures.dup;
        string[] names;
        if(indices) foreach(p;indices.params) {
            initial[p]=local(p.getName);
            names~=initial[p];
        }
        auto callbacksHere=fd in callbackParameters;
        if(fd !in typeInstances) foreach(p;fd.params) {
            if(callbacksHere && p in *callbacksHere) continue;
            auto v=local(p.getName);
            initial[p]=v;
            openLocals(v,p.witnesses,p.opened,initial);
            names~=v;
        }
        // The two interpretations of the prefix are scoped together.
        // A local read and a draw have different effects at a query.
        string body;
        auto seq=fd.body_.s;
        if(replaysPaths) replay.plan=VisitPlan.build(fd.body_);
        if(!replay.plan.loops.length && !replay.plan.branching && seq.length && fd.ret is ℝ()) if(auto r=cast(ReturnExp)seq[$-1])
            if(auto q=cast(CallExp)r.e) if(isBuiltInCall(q)==BuiltIn.Expectation && (seq.length>1 || q.arg.type is ℝ())) {
                auto visit=queryScope(seq[0..$-1],initial,fd.ret,(Locals env) {
                    auto joint=queryArgument(q,env,ℝ());
                    auto effect=this.effect(q.arg,env,fd.ret,(unused,after)=>checked?"result":"ret result");
                    return "query " ~ paren(joint) ~ " " ~ paren("fun result => " ~ effect);
                });
                body=(checked?"expectationAtChecked":"expectationAt") ~ " fun query =>\n  " ~ indent(visit);
            }
        string finish(Locals env) {
            if(fd.isConstructor) return point(initialized(env));
            if(fd.ret is unit) return updating(fd) ? updatedAnswer("some ()",env) : point("some ()");
            throw unsupported(fd);
        }
        import qsymretry : retryTrial;
        auto trial=retryTrial(fd);
        if(trial.probability) {
            retry=recursive=true;
            auto stop=queryScope(trial.again?seq[1..$]:trial.stop.s,initial,fd.ret,&finish);
            body=(checked?"retryChecked ":"retryThen ") ~ constant(trial.probability) ~
                 (trial.again?" true (":" false (") ~ stop ~ ") (of_decide_eq_true rfl)";
        }
        if(!body && (replay.plan.loops.length || replay.plan.branching)) {
            replay.entry=initial;
            body=statements(seq,initial,updating(fd)?methodResultType(fd):(output?output:fd.ret),&finish);
            body=replay.definitions ~ body;
        }
        if(!body) body=queryScope(seq,initial,updating(fd) ? methodResultType(fd) : (output?output:fd.ret),&finish);
        bool rec=callsSelf.get(fd,false);
        recursive|=rec;
        // A recursive row producer can be translated using finite stages.
        // Keep the full fixed point here and prove any use of a rank.
        if(rec && !checked && cast(VectorTy)fd.ret && rowElement(fd.ret)) callbacks[fd]=true;
        if(auto back=fd in backEdges) {
            callbacks[fd]=true;
            body="let " ~ *back ~ " := self\n" ~ body;
        }
        backEdges.remove(fd);
        callsSelf.remove(fd);
        import qsyminspection : pointInspection;
        bool inspect=rec && checked && pointInspection(fd);
        if(!names.length) return rec?(inspect?"inspectSelf":"recursive") ~ " fun self =>\n  " ~ indent(body):body;
        if(!state) state=fd.ftype.dom;
        bool unpack=indices || (callbacksHere ? names.length>1 : fd.isTuple);
        auto name=unpack?fresh():names[0];
        if(unpack) body=unpackFields(state,name,names) ~ body;
        auto prefix=rec?(inspect?"inspectAt":"recursiveAt") ~ " fun self ":"fun ";
        return prefix ~ paren(name ~ " : " ~ carrier(state)) ~ " =>\n  " ~ indent(body);
    }

    // When a callback captures its enclosing recursive function the target
    // may use finite stages. Offer each natural projection to the Lean proof.
    // The body still denotes recursiveAt. Lean checks both the descent claim
    // and that the chosen projection gives exactly the emitted kernel.
    void rankHints(FunctionDef fd,string name) {
        string[] choices, ranks;
        bool rows;
        auto domain=fd.ftype.dom;
        auto first=fd.isTuple?suffixStart(domain.isTupleTy):0;
        string field="arg";
        foreach(i,p;fd.params) {
            auto component=!fd.isTuple ? field : i<first ? field ~ ".1" :
                text(field," ⟨",i-first,", of_decide_eq_true rfl⟩");
            if(i<first) field~=".2";
            auto array=cast(ArrayTy)p.vtype;
            if(array) {
                rows=true;
                component=paren(component) ~ ".1";
            } else if(p.vtype !is ℕt()) continue;
            auto rank=fd.isTuple || array ? paren("fun arg : " ~ carrier(domain) ~ " => " ~ component) : "id";
            ranks~=rank;
            choices~="    | psi_ranked_translation " ~ rank;
        }
        if(!choices.length) return;
        foreach(i,major;ranks) foreach(j,minor;ranks) if(i!=j)
            choices~="    | psi_lex_translation " ~ major ~ ", " ~ minor;
        auto openRow=rows && slices ?
            "    simp only [rowLength, checkedSlice, PSI.sliceRow, sliceLength, PSI.halfOpen, naturalPosition, packMember]\n" : "";
        rankProofs~="  | unfold source " ~ name ~ "\n" ~ openRow ~ "    first\n" ~ choices.join("\n");
    }

    string unpackFields(Expression state,string name,string[] names) {
        auto first=suffixStart(state.isTupleTy);
        string unpack;
        foreach(i,v;names) {
            auto field=i<first ? name ~ ".1" : text(name," ⟨",i-first,", of_decide_eq_true rfl⟩");
            unpack~="let " ~ v ~ " := " ~ field ~ "\n";
            if(i<first) name~=".2";
        }
        return unpack;
    }
}

// Use the same product and homogeneous-suffix convention as unpackFields.
string inspectionFields(FunctionDef fd,string proof) {
    if(!fd.isTuple) return proof.replace("@field0@","x");
    auto writer=new SourceWriter;
    writer.checked=true;
    auto first=writer.suffixStart(fd.ftype.dom.isTupleTy);
    string name="x";
    string[] xs;
    foreach(i,p;fd.params) {
        auto field=i<first ? name ~ ".1" : text("(",name," ⟨",i-first,", of_decide_eq_true rfl⟩)");
        proof=proof.replace(text("@field",i,"@"),field);
        if(i>=first) xs~="some " ~ field;
        if(i<first) name~=".2";
    }
    auto eta=text("    have eta : fields ",xs.length," [",xs.join(", "),"] rfl = some ",name," := by psi_pack_fields\n");
    return proof.replace("@repack@",eta);
}
