// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymfiniteloops;

import qsym.absorption : AbsorptionRow, AbsorptionSolution, solveAbsorption;
import qsym.binding : BoundOp, BoundTerm;
import qsym.finite : finiteSupport, WeightedAtom;
import qsym.functional : FunctionSyntax;
import qsym.ir : Arena, Builtin, Op, Rational, Session;
import qsym.simplify : Options, DensityMode;
import std.array : join;

struct ExitLaw {
    struct Atom {
        string value;
        Rational weight;
    }
    Atom[] exits, returns;
    Rational failure;
}

private enum Action { step, exit, returned, error }
private struct Visit {
    Action action;
    string value;
}

// A visit yields (continue?, x1, ..., xn) with optional (returned?, result),
// an assertion marker, or no outcome. Use qsym to reduce each concrete row.
// The step cannot see the continuation or inspect a recursive call.
private bool readRow(Arena arena, string term, string[] types, string returnType, bool tagged,
                     bool delegate(Visit, Rational) edge) {
    FunctionSyntax syntax;
    auto result = syntax.run(arena, term, [], Options(DensityMode.preserve, false));
    if (result.scalarOnly || result.exhausted || syntax.scalar.variables.length ||
        syntax.functions.length) return false;
    auto b = result.bindings;
    WeightedAtom[] atoms;
    if (!finiteSupport(arena, b, result.reduction.output, atoms)) return false;

    bool scalar(BoundTerm t, out Rational number) {
        auto field = b.node(t);
        if (field.op != BoundOp.scalar) return false;
        auto value = arena.at(field.data);
        auto v = arena.view(value);
        while (v.op == Op.builtin && v.value >= Builtin.castNZ && v.value <= Builtin.castRC) {
            value = arena.viewChild(value, 0);
            v = arena.view(value);
        }
        if (!arena.isNumber(value) || !arena.number(value).im.zero) return false;
        number = arena.number(value).re;
        return number.words <= 16;
    }

    // finiteSupport observes only the terminal measure. Here a possibly
    // partial continuation still follows the loop, so do not silently drop
    // an atom underneath a strict zero scale, or combine signed paths.
    size_t budget = 512;
    bool positiveScales(BoundTerm t) {
        if (!budget) return false;
        --budget;
        auto n = b.node(t);
        if (n.op == BoundOp.distributionAdd)
            return positiveScales(b.at(n.a)) && positiveScales(b.at(n.b));
        if (n.op != BoundOp.distributionScale) return true;
        Rational scale;
        return scalar(b.at(n.a), scale) && scale > Rational(0) && positiveScales(b.at(n.b));
    }
    if (!positiveScales(result.reduction.output)) return false;

    string literal(BoundTerm t, string type) {
        if (type == "𝔹") {
            auto field = b.node(t);
            if (field.op != BoundOp.scalar) return null;
            auto v = arena.view(arena.at(field.data));
            if (v.op != Op.boolLit) return null;
            return v.value ? "true" : "false";
        }
        Rational number;
        if (!scalar(t, number)) return null;
        return "(" ~ number.toString ~ ":" ~ type ~ ")";
    }

    Rational total;
    foreach (atom; atoms) {
        total = total + atom.weight;
        if (atom.weight < Rational(0) || total > Rational(1) || total.words > 32) return false;
        auto row = b.node(b.at(b.node(atom.dirac).a));
        if (tagged) {
            if (row.op == BoundOp.distributionZero) {
                if (!edge(Visit(Action.error), atom.weight)) return false;
                continue;
            }
            if (row.op != BoundOp.distributionDirac) return false;
            row = b.node(b.at(row.a));
        }
        string[] fields;
        auto components = ["𝔹"] ~ types;
        if (returnType) components ~= ["𝔹", returnType];
        foreach (type; components) {
            if (row.op != BoundOp.pair && row.op != BoundOp.vectorCons) return false;
            auto field = literal(b.at(row.a), type);
            if (!field) return false;
            fields ~= field;
            row = b.node(b.at(row.b));
        }
        if (row.op != BoundOp.unit && row.op != BoundOp.vectorNil) return false;
        Visit dest;
        if (returnType && fields[$-2] == "true") dest = Visit(Action.returned, fields[$-1]);
        else {
            dest.action = fields[0] == "true" ? Action.step : Action.exit;
            auto values = fields[1 .. types.length+1];
            dest.value = values.length == 1 ? values[0] : "(" ~ values.join(",") ~ ")";
        }
        if (!edge(dest, atom.weight)) return false;
    }
    return true;
}

// Solve only a complete reachable graph. A work bound is a reason to
// keep the source fixed point; it never truncates a probability tail.
bool finiteWhile(string visit, string[] seeds, string[] types, string returnType,
                 bool tagged, out ExitLaw[] laws) {
    if (visit.length > 8192) return false;
    auto session = Session.open();
    auto arena = session.arena;
    Visit[] states;
    foreach (seed; seeds) states ~= Visit(Action.step, seed);
    AbsorptionRow[] rows;
    for (size_t i; i < states.length; ++i) {
        AbsorptionRow row;
        bool edge(Visit dest, Rational weight) {
            uint j;
            while (j < states.length && states[j] != dest) ++j;
            if (j == 32) return false; // qsym's absorption graph bound
            if (j == states.length) states ~= dest;
            row.successors ~= j;
            row.weights ~= weight;
            return true;
        }
        if (states[i].action != Action.step) row.emission = Rational(1);
        else if (!readRow(arena, visit ~ "(" ~ states[i].value ~ ")", types, returnType, tagged, &edge)) return false;
        rows ~= row;
    }

    // Each unit-emission row marks a separate exit. Closed classes have
    // no positive path to any emission and contribute zero to the least
    // solution, just like rejected observations.
    AbsorptionSolution solution;
    if (!solveAbsorption(rows, solution, true)) return false;
    laws.length = seeds.length;
    foreach (i, dest; states) if (dest.action != Action.step) {
        foreach (j, ref law; laws) {
            auto hit = solution.hits[i][j];
            if (hit.zero) continue;
            auto atom = ExitLaw.Atom(dest.value, hit);
            if (dest.action == Action.exit) law.exits ~= atom;
            else if (dest.action == Action.returned) law.returns ~= atom;
            else law.failure = hit;
        }
    }
    return true;
}

// Advance a sparse distribution through a deterministic number of visits.
// A repeat shares one kernel. An indexed loop can supply a kernel for
// each index. Cache rows by kernel and state. A failure or early return
// is terminal and never executes any of the remaining visits.
bool finiteRepeat(string[] visits, string[] seeds, string[] types, string returnType,
                  bool tagged, size_t count, out ExitLaw[] laws) {
    if (!count || count > 512 || (visits.length != 1 && visits.length != count)) return false;
    foreach (visit; visits) if (visit.length > 8192) return false;
    struct Edge {
        Visit dest;
        Rational weight;
    }
    struct Frontier {
        Edge[] entries;
        size_t[Visit] index;
        bool add(Visit dest, Rational weight) {
            if (auto i = dest in index) {
                auto w = entries[*i].weight + weight;
                if (w.words > 128) return false;
                entries[*i].weight = w;
            } else {
                if (entries.length >= 128 || weight.words > 128) return false;
                index[dest] = entries.length;
                entries ~= Edge(dest, weight);
            }
            return true;
        }
    }
    auto session = Session.open();
    Edge[][string][] cache;
    cache.length = visits.length;
    size_t work, cached;
    foreach (seed; seeds) {
        Frontier current;
        current.add(Visit(Action.step, seed), Rational(1));
        foreach (k; 0 .. count) {
            auto stage = visits.length == 1 ? 0 : k;
            Frontier next;
            foreach (entry; current.entries) {
                auto dest = entry.dest;
                if (dest.action != Action.step) {
                    if (!next.add(dest, entry.weight)) return false;
                    continue;
                }
                if (dest.value !in cache[stage]) {
                    if (++cached > 192) return false;
                    Frontier row;
                    auto term = visits[stage] ~ "(" ~ dest.value ~ ")";
                    if (!readRow(session.arena, term, types, returnType, tagged, &row.add)) return false;
                    cache[stage][dest.value] = row.entries;
                }
                foreach (edge; cache[stage][dest.value]) {
                    if (++work > 8192 || !next.add(edge.dest, entry.weight * edge.weight)) return false;
                }
            }
            current = next;
        }
        ExitLaw law;
        foreach (entry; current.entries) {
            auto atom = ExitLaw.Atom(entry.dest.value, entry.weight);
            if (entry.dest.action == Action.error) law.failure = entry.weight;
            else if (entry.dest.action == Action.returned) law.returns ~= atom;
            else law.exits ~= atom;
        }
        laws ~= law;
    }
    return true;
}
