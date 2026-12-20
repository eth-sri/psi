// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymshape;

import ast.declaration : FunctionDef;
import ast.expression : CallExp, CatExp, Expression, ForExp, Identifier, LetExp, ReturnExp, VectorForExp, withoutIdentityAnnotations;
import ast.semantic_ : isPreludeCall;
import ast.type : VectorTy;

// A lowering preference shared by the qsym translation and the Lean
// source embedding. A short literal loop can expand to a fold. Longer
// and symbolic loops keep their counters in a recursive kernel.
enum loopUnrollThreshold = 10;

private Expression fillElement(Expression t) {
    import ast.type : ArrayTy;
    if(auto v=cast(VectorTy)t) return v.next;
    if(auto a=cast(ArrayTy)t) return a.next;
    return null;
}

// Results can contain several independent rows, or a row and a scalar.
// Hidden length witnesses in an array result precede the user fields.
private bool hasRow(Expression t) {
    import ast.type : TupleTy, UnionTy;
    while(auto u=cast(UnionTy)t) t=u.cod;
    if(fillElement(t)) return true;
    if(auto tuple=cast(TupleTy)t) foreach(field;tuple.types) if(fillElement(field)) return true;
    return false;
}

// A fold can expand every outcome before qsym sees the row update.
// Preserve the range kernel on a first pass. All writes, bounds checks
// and draws remain in the body, including any reads of earlier entries.
bool keepRowLoop(ForExp loop, Expression resultType, Identifier seed=null) {
    import ast.expression : AssignExp, IndexExp;
    import qsymobserve : unscopedStatement;
    if(!loop) return false;
    auto r=loop.aggr.isRange;
    if(!r || r.step || r.leftExclusive || !r.rightExclusive) return false;
    auto lo=r.left.asIntegerConstant(true), hi=r.right.asIntegerConstant(true);
    if(!lo || lo.get()!=0 || hi && hi.get()<0) return false;
    // A short fold can compute scalar observations directly. For symbolic
    // and longer ranges, preserve the kernel even when the exit consumes
    // the entire row and returns only a scalar.
    if(hi && hi.get()<=loopUnrollThreshold && !hasRow(resultType)) return false;
    foreach(e;loop.bdy.s) if(auto a=cast(AssignExp)unscopedStatement(e))
        if(auto write=cast(IndexExp)a.e1) if(auto i=cast(Identifier)write.a)
            if(i.meaning is loop.loopVar) {
                if(!seed) return true;
                if(auto x=cast(Identifier)write.e)
                    if(x.meaning.isSplitFrom(seed.meaning)) return true;
            }
    return false;
}

// Only change the carrier of a returned local whose constructor and
// indexed writes are connected by the checker's declaration graph.
// The loop exit retains the complete continuation, including later draws.
struct VectorFill {
    Expression[] seeds;
    Expression output;
    string name;
    bool stores(Expression e) {
        foreach(seed;seeds) if(seed is e) return true;
        return false;
    }
}

private Expression vectorSeed(Identifier result, Expression[] body) {
    import ast.expression : DefineExp;
    import ast.semantic_ : isPreludeSymbol;
    import qsymobserve : unscopedStatement;
    import std.algorithm : canFind;
    auto sources=result.meaning.derivedSequence;
    foreach(i,s;body) {
        auto def=cast(DefineExp)unscopedStatement(s);
        if(!def) continue;
        auto id=cast(Identifier)def.e1;
        auto call=cast(CallExp)def.e2;
        if(!id || !call || !sources.canFind(id.meaning)) continue;
        auto f=call.e;
        if(auto inst=cast(CallExp)f) if(inst.isSquare) f=inst.e;
        if(isPreludeSymbol(cast(Identifier)f)!="vector") continue;
        foreach(step;body[i+1..$])
            if(keepRowLoop(cast(ForExp)unscopedStatement(step),result.type,id)) return call;
    }
    return null;
}

// The checker assigns one output name to an existential package. When
// there is an explicit return tuple, recover each visible field's name.
private string[] tupleLabels(FunctionDef fd) {
    import ast.expression : TupleExp, withoutForwarding;
    import qsymobserve : unscopedStatement;
    if (!fd.body_ || !fd.body_.s.length) return null;
    auto ret = cast(ReturnExp)unscopedStatement(fd.body_.s[$-1]);
    if (!ret || !ret.e) return null;
    auto tuple = cast(TupleExp)withoutForwarding(ret.e);
    if (!tuple) return null;
    bool[string] used;
    foreach (p; fd.params) used[p.getName] = true;
    string[] names;
    foreach (x; tuple.e) {
        auto id = cast(Identifier)withoutForwarding(x);
        auto name = id ? id.name : "r";
        while (name in used) name ~= "'";
        used[name] = true;
        names ~= name;
    }
    return names;
}

// Only PSI's actual row fields authorize a finite lookup observation.
// Other length/function pairs keep their full function semantics.
bool rowFields(FunctionDef fd, out uint packs, out bool[] rows, out string[] names) {
    import ast.type : ArrayTy, UnionTy;
    import ast.expression : Id;
    import qsymunions : openedVector;
    import std.algorithm : canFind;
    auto shape = fd.ret;
    Id[] hidden;
    while (auto u = cast(UnionTy)shape) {
        ++packs;
        hidden ~= u.name;
        shape = u.cod;
    }
    auto fields = shape.isTupleTy;
    if (!fields || fields.length < 2 || fields.length > 64) return false;
    foreach (i; 0 .. fields.length) {
        auto v = cast(VectorTy)fields[i];
        rows ~= cast(ArrayTy)fields[i] !is null || v && (openedVector(v) || v.num.hasAnyFreeVar(hidden));
    }
    if (!rows.canFind(true)) return false;
    names = packs ? tupleLabels(fd) : fd.retNames;
    return names.length == fields.length;
}

VectorFill vectorFill(FunctionDef fd) {
    import ast.expression : TupleExp, withoutForwarding;
    import ast.type : ArrayTy, UnionTy, arrayTy, tupleTy;
    import qsymobserve : unscopedStatement;
    import std.array : join;
    VectorFill fill;
    if(!fd.body_ || !hasRow(fd.ret)) return fill;
    auto body=fd.body_.s;
    if(body.length<3) return fill;
    auto ret=cast(ReturnExp)unscopedStatement(body[$-1]);
    if(!ret || !ret.e) return fill;
    auto result=withoutForwarding(ret.e);
    auto tuple=cast(TupleExp)result;
    body=body[0..$-1];
    // The checker assigns one result name to an existential package.
    // Keep that package intact and expose the source names to the printer.
    if(tuple && cast(UnionTy)fd.ret) {
        foreach(s;body) if(keepRowLoop(cast(ForExp)unscopedStatement(s),fd.ret)) {
            fill.name=tupleLabels(fd).join(",");
            break;
        }
        return fill;
    }
    auto fields=fd.ret.isTupleTy;
    if(tuple && (!fields || fields.length!=tuple.e.length)) return fill;
    Expression[] types;
    foreach(i,x;tuple?tuple.e:[result]) {
        auto t=tuple?fields[i]:fd.ret;
        // A local width may be known during translation but unable to
        // escape the entry. The checker then returns an array.
        auto id=cast(Identifier)withoutForwarding(x);
        auto element=fillElement(t);
        if(id && cast(VectorTy)id.type && element && (cast(ArrayTy)t || t.isTupleTy))
            if(auto seed=vectorSeed(id,body)) {
                fill.seeds~=seed;
                t=arrayTy(element);
                if(!tuple) fill.name=id.name;
            }
        types~=t;
    }
    if(fill.seeds.length) fill.output=tuple?tupleTy(types):types[0];
    return fill;
}

// A dependent vector producer returns a length and a lookup function.
// This remains its calling convention at a constant argument.
FunctionDef rowProducer(Expression e) {
    auto c=cast(CallExp)e;
    if(!c || c.isSquare || !cast(VectorTy)c.type || isPreludeCall(c)) return null;
    auto id=cast(Identifier)c.e;
    auto fd=id && id.meaning ? cast(FunctionDef)id.meaning.canonicalSource : null;
    if(!fd || fd.isSquare || !fd.body_ || !fd.params.length || !cast(VectorTy)fd.ret || fd.ret.isTupleTy)
        return null;
    return fd;
}

// Preserve the ordinary result axes for small tuples. For wide results,
// keep an existing row as one axis instead of expanding every projection.
// Native vector literals still use the native vector representation.
enum compactProduct = 16;

private bool rowComprehension(Expression e) {
    auto comp=cast(VectorForExp)e;
    return comp && comp.fe.aggr.isRange;
}

bool compactRow(Expression e) {
    auto v=cast(VectorTy)e.type;
    return v && v.isTupleTy && v.isTupleTy.length>=compactProduct && (rowProducer(e) || rowComprehension(e));
}

bool groupedRow(FunctionDef fd) {
    static bool row(Expression e) {
        if(!e) return false;
        e=withoutIdentityAnnotations(e);
        if(auto l=cast(LetExp)e) if(auto f=l.isForward(true)) return row(f);
        if(auto cat=cast(CatExp)e) return row(cat.e1)||row(cat.e2);
        return rowProducer(e) !is null || rowComprehension(e);
    }
    auto v=cast(VectorTy)fd.ret;
    if(!v || !v.isTupleTy || v.isTupleTy.length<compactProduct || !fd.body_) return false;
    foreach(e;fd.body_.subexpressions)
        if(auto r=cast(ReturnExp)e) if(row(r.e)) return true;
    return false;
}
