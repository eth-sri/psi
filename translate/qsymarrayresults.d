// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymarrayresults;

import ast.expression : Expression;
import ast.type : ArrayTy, VectorTy;
import qsym.binding : BoundOp, BoundTerm;
import qsym.finite : WeightedAtom;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op;

bool containsArray(Expression type) {
    if (cast(ArrayTy)type) return true;
    if (auto vector = cast(VectorTy)type) return containsArray(vector.next);
    if (auto fields = type.isTupleTy)
        foreach (i; 0 .. fields.length)
            if (containsArray(fields[i])) return true;
    return false;
}

// Reify the finite prefix of each PSI lookup for display only. Each point
// can have its own dimension, so these display tuples must never be used
// as a replacement for the original (length, lookup) distribution.
bool expandArrays(Arena arena, FunctionResult law, Expression type, ref WeightedAtom[] support) {
    auto b = law.bindings;
    auto ctx = b.empty();
    size_t remaining = 1024;

    bool expand(BoundTerm point, Expression source, out BoundTerm display) {
        if (!remaining) return false;
        --remaining;
        auto value = b.node(point);
        BoundTerm[] entries;
        if (auto array = cast(ArrayTy)source) {
            if (value.op != BoundOp.pair) return false;
            auto size = b.node(b.at(value.a)), tail = b.node(b.at(value.b));
            if (size.op != BoundOp.scalar || !arena.isNumber(arena.at(size.data)) ||
                tail.op != BoundOp.vectorCons || b.node(b.at(tail.b)).op != BoundOp.vectorNil) return false;
            auto n = arena.number(arena.at(size.data)).re;
            auto lookup = b.at(tail.a);
            if (!n.small || n.integer < 0 || n.integer > 256 || b.node(lookup).op != BoundOp.lambda)
                return false;
            foreach (i; 0 .. n.integer) {
                auto index = b.scalar(ctx,arena.natural_(i));
                auto term = b.normalize(b.apply(lookup,index),1024,true);
                BoundTerm entry;
                if (term.exhausted || !expand(term.output,array.next,entry)) return false;
                entries ~= entry;
            }
        } else if (auto fields = source.isTupleTy) {
            if (fields.length > 256) return false;
            foreach (i; 0 .. fields.length) {
                if (value.op != BoundOp.pair && value.op != BoundOp.vectorCons) return false;
                BoundTerm entry;
                if (!expand(b.at(value.a),fields[i],entry)) return false;
                entries ~= entry;
                value = b.node(b.at(value.b));
            }
            if (value.op != BoundOp.unit && value.op != BoundOp.vectorNil) return false;
        } else {
            if (value.op != BoundOp.scalar) return false;
            auto t = arena.at(value.data);
            auto v = arena.view(t);
            while (v.op == Op.builtin && v.value >= Builtin.castNZ && v.value <= Builtin.castQR) {
                t = arena.viewChild(t,0);
                v = arena.view(t);
            }
            if (v.op == Op.boolLit) display = b.scalar(ctx,arena.natural_(v.value ? 1 : 0));
            else if (arena.isNumber(t)) display = point;
            else return false;
            return true;
        }
        display = b.tuple(ctx,entries);
        return true;
    }

    // Distinct lookup closures can describe the same array.
    size_t[uint] indices;
    WeightedAtom[] result;
    foreach (atom; support) {
        BoundTerm display;
        if (!expand(b.at(b.node(atom.dirac).a),type,display)) return false;
        if (auto i = display.id in indices) result[*i].weight = result[*i].weight + atom.weight;
        else {
            indices[display.id] = result.length;
            result ~= WeightedAtom(b.distribution(ctx,BoundOp.distributionDirac,[display]),atom.weight);
        }
    }
    support = result;
    return true;
}

unittest {
    import ast.type : arrayTy, ℕt;
    import qsym.finite : functionSupport;
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;

    auto session = Session.open();
    auto arena = session.arena;
    FunctionSyntax syntax;
    bool canExpand(string term) {
        auto law = syntax.run(arena,term);
        WeightedAtom[] points;
        assert(functionSupport(arena,law.bindings,law.reduction.output,points));
        return expandArrays(arena,law,arrayTy(ℕt()),points);
    }
    // Undefinedness outside the length is harmless. Inside it, keep the
    // original expression, including every other branch of the mixture.
    enum valid = "δ(((1:ℕ),λ(i:ℕ).if i<1 then i else undefined(ℕ)))";
    enum missing = "δ(((2:ℕ),λ(i:ℕ).if i<1 then i else undefined(ℕ)))";
    assert(canExpand(valid));
    assert(!canExpand("addD(" ~ valid ~ "," ~ missing ~ ")"));
    assert(!canExpand("δ(((257:ℕ),λ(i:ℕ).i))"));
}
