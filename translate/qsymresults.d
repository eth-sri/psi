// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymresults;

import qsym.binding : BoundOp, BoundTerm;
import qsym.functional : FunctionSyntax, FunctionResult, unaryCall;
import qsym.ir : Arena, Op;
import std.array : join;

private string atomAt(string axis, string value, bool pmf, bool cdf) {
    if (cdf) return "[" ~ value ~ "≤" ~ axis ~ "]";
    return pmf ? "[" ~ axis ~ "=" ~ value ~ "]" : unaryCall("δ",value) ~ "[" ~ axis ~ "]";
}

// A presentation-only operation on an already identified point. Preserve
// type annotations inside tuples and print one factor per named coordinate.
string formatPoint(Arena arena, ref FunctionSyntax syntax, FunctionResult law,
                   BoundTerm point, string[] names, bool pmf = false, bool cdf = false) {
    auto b = law.bindings;
    auto part = law;
    part.outputAxis = null;
    string field(BoundTerm term) {
        auto n = b.node(term);
        if (n.op == BoundOp.scalar) {
            auto t = arena.at(n.data);
            auto q = arena.view(t);
            if (q.op == Op.boolLit) return q.value ? "1" : "0";
            return syntax.scalar.format(arena,t);
        }
        part.reduction.output = term;
        return syntax.format(arena,part);
    }
    if (!names.length) return "1";
    if (names.length == 1) return atomAt(names[0],field(point),pmf,cdf);
    string[] factors;
    foreach (name; names) {
        auto node = b.node(point);
        if (node.op != BoundOp.pair && node.op != BoundOp.vectorCons) return null;
        factors ~= atomAt(name,field(b.at(node.a)),pmf,cdf);
        point = b.at(node.b);
    }
    if (b.node(point).op != BoundOp.unit && b.node(point).op != BoundOp.vectorNil) return null;
    return factors.join("·");
}
