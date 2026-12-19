// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymshape;

import ast.declaration : FunctionDef;
import ast.expression : CallExp, CatExp, Expression, Identifier, LetExp, ReturnExp, VectorForExp, withoutIdentityAnnotations;
import ast.semantic_ : isPreludeCall;
import ast.type : VectorTy;

// A lowering preference shared by the qsym translation and the Lean
// source embedding. A short literal loop can expand to a fold. Longer
// and symbolic loops keep their counters in a recursive kernel.
enum loopUnrollThreshold = 10;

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
