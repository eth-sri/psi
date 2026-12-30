// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymshape;

import ast.declaration : FunctionDef;
import util : ℤ;
import ast.expression : CallExp, CatExp, Expression, ForExp, ForRange, Identifier, LetExp, ReturnExp, VectorForExp, withoutIdentityAnnotations;
import ast.semantic_ : isPreludeCall;
import ast.type : VectorTy, FunTy;

// A lowering preference shared by the qsym translation and the Lean
// source embedding. A short literal loop can expand to a fold. Longer
// and symbolic loops keep their counters in a recursive kernel.
enum loopUnrollThreshold = 10;

// A fold shares the code of the body, but can still duplicate the
// continuation at each decision. Prefer a kernel if its potential
// paths exceed the finite observer's budget of 64 leaves. This is a
// cost estimate only. The ordinary fold remains available on failure.
bool keepBranchingLoop(Expression body, int trips) {
    import ast.expression : IteExp;
    if(trips<2 || trips>loopUnrollThreshold) return false;
    // Finite alternatives alone often reduce to a small table already
    // in a fold. Real-valued calls can leave a fresh integral in every
    // copy of the continuation, even for a small discrete output.
    import ast.type : ℝ;
    int decisions;
    bool realCall;
    foreach(e;body.subexpressions) {
        if(cast(IteExp)e) ++decisions;
        if(cast(CallExp)e && e.type is ℝ()) realCall=true;
        if(realCall && decisions*trips>6) return true;
    }
    return false;
}

// Limit the product of static trip counts along each path. A residual
// kernel must keep its back edge as a direct application, so its body
// has no allowance for passing that edge to a nested step combinator.
struct LoopBudget {
    private int remaining=loopUnrollThreshold;
    bool nested;
    bool admits(int trips) const {
        return remaining>0 && trips>=0 && trips<=remaining;
    }
    LoopBudget body(int trips) const {
        return LoopBudget(admits(trips) && trips>0 ? remaining/trips : 0,true);
    }
}

// Resolve the same finite range shape in both embeddings. Only the
// representation of a loop depends on this calculation. Its bounds
// are still evaluated once in the original program order.
int shortRangeCount(ForRange range, scope bool delegate(Expression, out size_t) natural,
                    scope void delegate(ℤ) visit=null) {
    import ast.expression : SubExp, UMinusExp;
    import util : floordiv, floormod;
    bool known(Expression e, out ℤ value) {
        size_t n;
        if(natural(e,n)) {
            value=ℤ(n);
            return true;
        }
        if(auto sub=cast(SubExp)e) {
            size_t l,r;
            if(!natural(sub.e1,l) || !natural(sub.e2,r)) return false;
            value=ℤ(l)-ℤ(r);
            return true;
        }
        if(auto neg=cast(UMinusExp)e) if(natural(neg.e,n)) {
            value=-ℤ(n);
            return true;
        }
        return false;
    }
    ℤ l,u,step=ℤ(1);
    if(!known(range.left,l) || !known(range.right,u)) return -1;
    if(range.step && (!known(range.step,step) || step==0)) return -1;
    // Align the first index with the same anchor as forLoop. For a
    // descending range the floor remainder has the sign of the step.
    auto anchor=range.leftExclusive==range.rightExclusive?floordiv(l+u,ℤ(2)):range.leftExclusive?u:l;
    auto adjust=floormod(anchor-l,step);
    if(range.leftExclusive && adjust==0) adjust=step;
    auto index=l+adjust;
    foreach(int i;0..loopUnrollThreshold+1){
        if((step>0?index>u:index<u) || (range.rightExclusive && index==u)) return i;
        if(visit) visit(index);
        index+=step;
    }
    return -1;
}

// A type family argument is selected before supplying the runtime
// parameters of an ordinary call.
bool typeCallback(Expression type) {
    import ast.type : TypeTy;
    auto sig=cast(FunTy)type;
    if(!sig || !sig.isSquare) return false;
    foreach(p;sig.params) if(!cast(TypeTy)p.vtype) return false;
    return true;
}

// A type abstraction whose body and result are independent of the
// type arguments has an ordinary, uniform kernel. Its parameters can
// remain type codes when the function escapes its defining scope.
bool uniformTypeDomain(FunTy sig) {
    return typeCallback(sig) && sig.params.length && !sig.cod.hasAnyFreeVar(sig.names);
}

bool uniformTypeFamily(FunctionDef fd) {
    return fd.isSquare && fd.body_ && uniformTypeDomain(fd.ftype) &&
        !fd.body_.hasAnyFreeVar(fd.ftype.names);
}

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
bool keepRowLoop(ForExp loop, Expression resultType, int trips=-1, Identifier seed=null) {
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
    // Both embeddings already resolve local widths and computed endpoints
    // when checking the fold budget. Use that same information here so
    // that giving a short bound a name leaves the choice unchanged.
    bool shortRange=trips>=0 ? trips<=loopUnrollThreshold : hi && hi.get()<=loopUnrollThreshold;
    if(shortRange && !hasRow(resultType)) return false;
    foreach(e;loop.bdy.s) if(auto a=cast(AssignExp)unscopedStatement(e))
        if(auto write=cast(IndexExp)a.e1) if(auto i=cast(Identifier)write.a)
            if(i.meaning is loop.loopVar) {
                if(!seed) return true;
                if(auto x=cast(Identifier)write.e)
                    if(x.meaning.isSplitFrom(seed.meaning)) return true;
            }
    return false;
}

// A consumer such as a heterogeneous tuple update may need the ordinary
// native-vector representation. Retry before emitting any result.
class NeedNativeVector : Exception {
    this() { super("fixed vector consumer needs native storage"); }
}

// Preserve row storage from the constructor to the result. A change of
// carrier does not move the initializer, any write, or the continuation.
struct VectorFill {
    Expression[] seeds;
    Expression output;
    string name;
    bool stores(Expression e) {
        foreach(seed;seeds) if(seed is e) return true;
        return false;
    }
}

// A fixed-width constructor can also travel as a row. Keep a compact
// carrier at the result boundary when enumerating fields would create
// a wide product or erase the element type of an empty vector.
private bool repeatConstructor(Expression e) {
    import ast.semantic_ : isPreludeSymbol;
    auto call=cast(CallExp)e;
    if(!call) return false;
    auto f=call.e;
    if(auto inst=cast(CallExp)f) if(inst.isSquare) f=inst.e;
    return isPreludeSymbol(cast(Identifier)f)=="vector";
}

private Expression vectorSeed(Identifier result, Expression[] body, bool compact) {
    import ast.expression : ABinaryExp, AssignExp, DefineExp;
    import qsymobserve : unscopedStatement;
    import std.algorithm : canFind;
    auto sources=result.meaning.derivedSequence;
    foreach_reverse(i,s;body) {
        auto def=cast(ABinaryExp)unscopedStatement(s);
        auto assign=cast(AssignExp)def;
        if(!cast(DefineExp)def && !assign) continue;
        auto id=cast(Identifier)def.e1;
        if(!id) continue;
        auto destination=id.meaning;
        if(assign) foreach(r;assign.replacements)
            if(destination is r.previous || destination.isSplitFrom(r.previous)) destination=r.new_;
        if(!sources.canFind(destination)) continue;
        // Follow copies in reverse statement order. Projection at each
        // use is decided by its consumer, so aliases remain aliases.
        if(auto source=cast(Identifier)withoutIdentityAnnotations(def.e2)) {
            if(cast(VectorTy)source.type) sources~=source.meaning.derivedSequence;
            continue;
        }
        if(!repeatConstructor(def.e2)) continue;
        if(compact) return def.e2;
        foreach(step;body[i+1..$])
            if(keepRowLoop(cast(ForExp)unscopedStatement(step),result.type,-1,id)) return def.e2;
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
    if(!body.length) return fill;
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
        if(element && (cast(ArrayTy)t || t.isTupleTy)) {
            bool compact=!tuple && t.isTupleTy && (!t.isTupleTy.length || t.isTupleTy.length>=compactProduct);
            auto seed=id && cast(VectorTy)id.type ? vectorSeed(id,body,compact) :
                compact && repeatConstructor(x) ? x : null;
            if(seed) {
                fill.seeds~=seed;
                t=arrayTy(element);
                if(!tuple) {
                    fill.name=id ? id.name : "r";
                    bool used() {
                        foreach(p;fd.params) if(p.getName==fill.name) return true;
                        return false;
                    }
                    while(used()) fill.name~="'";
                }
            }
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
