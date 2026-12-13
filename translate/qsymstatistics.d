// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymstatistics;

import qsym.binding : BoundOp;
import qsym.finite : WeightedAtom, observedSupport, functionSupport;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;

// Tagged outcomes contain one inner Dirac on success and the empty
// measure on failure. Only unwrap this marker layer, leaving a returned
// Marginal as a distribution-valued point.
bool observedAtoms(Arena arena, FunctionResult law, bool tagged,
                   out WeightedAtom[] support, out Rational total, out Rational failure,
                   bool functions = false) {
    auto b = law.bindings;
    if (law.exhausted || b is null) return false;
    auto points = law.reduction.output;
    bool found = functions ? functionSupport(arena,b,points,support)
                           : observedSupport(arena,b,points,support);
    if (!found) return false;
    size_t count;
    foreach (atom; support) {
        total = total + atom.weight;
        if (tagged) {
            atom.dirac = b.at(b.node(atom.dirac).a);
            if (b.node(atom.dirac).op == BoundOp.distributionZero) {
                failure = failure + atom.weight;
                continue;
            }
            if (b.node(atom.dirac).op != BoundOp.distributionDirac) return false;
        }
        support[count++] = atom;
    }
    support = support[0 .. count];
    return true;
}

struct FiniteStatistics {
    Rational success, failure, moment;

    Rational error(bool normalize, bool noCheck) {
        if (!normalize || noCheck) return failure;
        auto total = success + failure;
        return total.zero ? Rational(1) : failure / total;
    }

    Rational expectation(bool normalize) {
        // Conditioning on termination and then success cancels total mass.
        // Without normalization rejected observations keep their lost mass.
        auto by = normalize ? success : Rational(1) - failure;
        return by.zero ? Rational(0) : moment / by;
    }
}

// Observe a closed scalar law once instead of integrating new copies of
// the program for the total mass, success mass, failure and first moment.
bool finiteStatistics(Arena arena, FunctionResult law, bool tagged, out FiniteStatistics stats) {
    WeightedAtom[] support;
    Rational total;
    if (!observedAtoms(arena,law,tagged,support,total,stats.failure)) return false;
    stats.success = total - stats.failure;
    auto b = law.bindings;
    foreach (atom; support) {
        auto point = b.node(b.at(b.node(atom.dirac).a));
        if (point.op != BoundOp.scalar) return false;
        auto t = arena.at(point.data);
        if (arena.sort(t) == Sort.complex) return false;
        auto v = arena.view(t);
        while (v.op == Op.builtin && v.value >= Builtin.castNZ && v.value <= Builtin.castQR) {
            t = arena.viewChild(t,0);
            v = arena.view(t);
        }
        if (v.op == Op.boolLit) {
            if (v.value) stats.moment = stats.moment + atom.weight;
        } else if (arena.isNumber(t)) {
            stats.moment = stats.moment + arena.number(t).re * atom.weight;
        } else return false;
    }
    return true;
}
