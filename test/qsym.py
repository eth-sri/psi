#!/usr/bin/env python3
"""Run the PSI → qsym regressions, checking the denotation of closed programs."""

import argparse
import re
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "test" / "qsym"


def atom(value):
    return f"massD(weightD(λ(x:ℝ).[x={value}],{{d}}))"


MASS = "massD({d})"
MEAN = "massD(weightD(λ(x:ℝ).x,{d}))"
SECOND = "massD(weightD(λ(x:ℝ).x^2,{d}))"

# In retry, the mass at 7 is the least solution of p = 1/2 + p/2.
# The while loop counts failures before a fair coin first stops it:
# P(N=k) = 2^(-k-1) for k >= 0, so E[N] = 1.
CASES = {
    "cobserve-joint-alias": (EXAMPLES / "cobserve-joint-alias.psi", {MASS: "1/3", MEAN: "1/3"}),
    "cobserve-joint-field": (EXAMPLES / "cobserve-joint-field.psi", {MASS: "1/2", MEAN: "1/4"}),
    "cobserve-joint-call": (EXAMPLES / "cobserve-joint-call.psi", {MASS: "1/4", MEAN: "1/4"}),
    "cobserve-stored-infer": (EXAMPLES / "cobserve-stored-infer.psi", {MASS: "1/2", atom(1): "1/2"}),
    "cobserve-normalized": (EXAMPLES / "cobserve-normalized.psi", {MASS: "1/2", atom(1): "1/2"}),
    # The excluded endpoint contributes a zero-scaled point at 2. A weight
    # must still be defined there. Total and guarded weights give zero.
    "cobserve-normalized-excluded": (
        EXAMPLES / "cobserve-normalized-excluded.psi",
        {
            MASS: "0",
            "massD(weightD(λ(y:ℝ).1/(y-2),{d}))": "undefined(ℝ)",
            "massD(weightD(λ(y:ℝ).if y=2 then 0 else 1/(y-2),{d}))": "0",
        },
    ),
    "cobserve-normalized-empty": (EXAMPLES / "cobserve-normalized-empty.psi", {MASS: "0"}),
    "cobserve-normalized-error": (EXAMPLES / "cobserve-normalized-error.psi", {MASS: "1/4", atom(1): "1/4"}),
    "bit-complement": (EXAMPLES / "bit-complement.psi", {atom(-1): "1/2", atom(-2): "1/2"}),
    "cobserve-quotient-joint": (ROOT / "test" / "disintegration.psi", {MASS: "1/8", MEAN: "1/24"}),
    "cobserve-quotient-error": (EXAMPLES / "cobserve-quotient-error.psi", {MASS: "1/8", atom(1): "1/8"}),
    "cobserve-retry-callback": (EXAMPLES / "cobserve-retry-callback.psi", {MASS: "1/4", atom(2): "1/8", atom(4): "1/8"}),
    "cobserve-method-scale": (EXAMPLES / "cobserve-method-scale.psi", {MASS: "1/8", atom(0): "1/8", atom(4): "0"}),
    "cobserve-filtered-helper": (EXAMPLES / "cobserve-filtered-helper.psi", {MASS: "1/8", atom(0): "1/8", atom(1): "0"}),
    "cobserve-filtered-triangle": (EXAMPLES / "cobserve-filtered-triangle.psi", {MASS: "1/4", atom("19/2"): "1/4", atom(10): "0"}),
    "cobserve-filtered-error": (EXAMPLES / "cobserve-filtered-error.psi", {MASS: "0"}),
    "cobserve-regular-power": (EXAMPLES / "cobserve-regular-power.psi", {MASS: "1/8", atom(-1): "1/16", atom(1): "1/16"}),
    "cobserve-shifted-power": (EXAMPLES / "cobserve-shifted-power.psi", {MASS: "1/4", atom(-2): "1/16", atom(0): "1/8", atom(2): "1/16"}),
    "cobserve-independent-discrete": (EXAMPLES / "cobserve-independent-discrete.psi", {MASS: "1", atom(0): "1/3", atom("3/2"): "1/3", atom(3): "1/3"}),
    "cobserve-independent-error": (EXAMPLES / "cobserve-independent-error.psi", {MASS: "0"}),
    "cobserve-prior-error": (EXAMPLES / "cobserve-prior-error.psi", {MASS: "0"}),
    "cobserve-recursive-center": (EXAMPLES / "cobserve-recursive-center.psi", {MASS: "1/2", atom(8): "1/2"}),
    "cobserve-callback-noise": (EXAMPLES / "cobserve-callback-noise.psi", {MASS: "1/8", atom(1): "1/8", atom(3): "0"}),
    "cobserve-index-mixture": (EXAMPLES / "cobserve-index-mixture.psi", {MASS: "3/32", atom(0): "3/32"}),
    "cobserve-cycle": (ROOT / "test" / "cobserveCycle.psi", {MASS: "3/8", "massD(weightD(λ(b:𝔹).[b],{d}))": "1/4"}),
    "cobserve-cycle-mapped": (EXAMPLES / "cobserve-cycle-mapped.psi", {MASS: "3/8", atom("3/4"): "1/8", atom(1): "1/4"}),
    "cobserve-inverse-error": (EXAMPLES / "cobserve-inverse-error.psi", {MASS: "1/8", atom(0): "1/8"}),
    "cobserve-fraction-target": (EXAMPLES / "cobserve-fraction-target.psi", {MASS: "9/8", atom("3/2"): "9/8"}),
    "cobserve-reciprocal": (ROOT / "test" / "cobserveReciprocal.psi", {MASS: "9/4", atom("3/2"): "9/4"}),
    "cobserve-fraction": (EXAMPLES / "cobserve-fraction.psi", {MASS: "3/2", atom(1): "3/2"}),
    "cobserve-asymptote": (EXAMPLES / "cobserve-asymptote.psi", {MASS: "0"}),
    "cobserve-index": (EXAMPLES / "cobserve-index.psi", {MASS: "1/4", atom(0): "1/4"}),
    "cobserve-jump": (EXAMPLES / "cobserve-jump.psi", {MASS: "3/8", atom(-2): "1/4", atom("1/2"): "1/8"}),
    "cobserve-helper-mixture": (ROOT / "test" / "cobserveArgumentMixture.psi", {MASS: "1/2", atom("1/2"): "1/2"}),
    "cobserve-folded": (EXAMPLES / "cobserve-folded.psi", {MASS: "1", atom("-1/2"): "1/2", atom("1/2"): "1/2"}),
    "cobserve-record-noise": (EXAMPLES / "cobserve-record-noise.psi", {MASS: "1/4", atom(0): "1/4", atom(3): "0"}),
    "cobserve-affine-noise": (EXAMPLES / "cobserve-affine-noise.psi", {MASS: "1/8", atom(1): "1/8", atom(0): "0"}),
    "cobserve-affine-error": (EXAMPLES / "cobserve-affine-error.psi", {MASS: "0"}),
    "cobserve-draws": (EXAMPLES / "cobserve-draws.psi", {MASS: "1/8", atom(8): "1/8"}),
    "cobserve-overlap": (EXAMPLES / "cobserve-overlap.psi", {MASS: "1/2"}),
    "cobserve-scale": (EXAMPLES / "cobserve-scale.psi", {MASS: "9/80", atom(0): "1/16", atom(-3): "1/20"}),
    "cobserve-variance": (EXAMPLES / "cobserve-variance.psi", {MASS: "1/4", atom(-1): "1/4"}),
    "cobserve-degenerate": (EXAMPLES / "cobserve-degenerate.psi", {MASS: "0"}),
    "cobserve-mixture": (EXAMPLES / "cobserve-mixture.psi", {MASS: "1/4", atom(1): "1/4", atom(0): "0"}),
    "cobserve-mixture-error": (EXAMPLES / "cobserve-mixture-error.psi", {MASS: "3/8", atom(1): "3/8"}),
    "cobserve-helper-expression": (EXAMPLES / "cobserve-helper-expression.psi", {MASS: "1/8", atom(4): "1/8"}),
    "cobserve-helper": (ROOT / "test" / "cobserveArgument.psi", {MASS: "1/2", atom(1): "1/2"}),
    "cobserve-helper-error": (EXAMPLES / "cobserve-helper-error.psi", {MASS: "1/8", atom(3): "1/8"}),
    "cobserve-square": (ROOT / "test" / "cobserveSquare.psi", {MASS: "1", atom("1/2"): "1", atom("-1/2"): "0"}),
    "cobserve-cube": (ROOT / "test" / "cobserveCube.psi", {MASS: "2/3", atom("1/2"): "2/3"}),
    "cobserve-critical": (EXAMPLES / "cobserve-critical.psi", {"defined({d})": "false", MASS: "undefined(ℝ)"}),
    "cobserve-excluded": (EXAMPLES / "cobserve-excluded.psi", {MASS: "0"}),
    "cobserve-correlated": (EXAMPLES / "cobserve-correlated.psi", {MASS: "1/2", atom(0): "1/2", atom(2): "0"}),
    "cobserve-invalid": (EXAMPLES / "cobserve-invalid.psi", {MASS: "0"}),
    "defective-tree": (EXAMPLES / "defective-tree.psi", {
        "{d}": "Λ(x:ℝ). (-sqrt(3)+2)·δ(7)[x]", MASS: "-sqrt(3)+2", atom(7): "-sqrt(3)+2",
    }),
    "tree-extinction": (EXAMPLES / "tree-extinction.psi", {MASS: "1/3", atom(1): "1/3"}),
    "walk-callbacks": (EXAMPLES / "walk-callbacks.psi", {
        MASS: "1", MEAN: "16/3", atom(4): "2/3", atom(8): "1/3",
        "massD(weightD(λ(x:ℝ).1/(x-4),{d}))": "undefined(ℝ)",
    }),
    "recursive-closure-exit": (EXAMPLES / "recursive-closure-exit.psi", {
        MASS: "1/2", atom(6): "1/4", atom(7): "1/4", atom(5): "0", atom(8): "0",
    }),
    "closed-class": (EXAMPLES / "closed-class.psi", {
        "{d}": "Λ(x:ℝ). 1/2·δ(7)[x]", MASS: "1/2", atom(7): "1/2",
        "λ(t:ℝ→ℝ).massD(weightD(t,{d}))": "λ(t:ℝ→ℝ). t(7)·(1/2)",
    }),
    "independent-walks": (EXAMPLES / "independent-walks.psi", {
        MASS: "1", atom(0): "4/9", atom(1): "4/9", atom(2): "1/9",
        "λ(y:ℝ).densityAtD({d},y)": "λ(y:{y:ℝ | y≠0∧(y≠2∧y≠1)}). (0:ℝ)",
    }),
    "boolean-walk": (EXAMPLES / "boolean-walk.psi", {
        MASS: "1", "massD(weightD(λ(b:𝔹).[b],{d}))": "1/3",
    }),
    "phased-walk": (EXAMPLES / "phased-walk.psi", {
        MASS: "1", atom(1): "1/3", atom(0): "2/3",
        "λ(t:ℝ→ℝ).massD(weightD(t,{d}))": "λ(t:ℝ→ℝ). t(0)·(2/3)+t(1)·(1/3)",
    }),
    "observed-walk": (EXAMPLES / "observed-walk.psi", {
        "{d}": "Λ(x:ℝ). 1/3·δ(7)[x]", MASS: "1/3", atom(7): "1/3",
    }),
    "gamblers-ruin": (EXAMPLES / "gamblers-ruin.psi", {
        MASS: "1", atom(1): "1/3", atom(0): "2/3",
        "λ(y:ℝ).densityAtD({d},y)": "λ(y:{y:ℝ | y≠0∧y≠1}). (0:ℝ)",
        "λ(y:ℝ).densityAtD(weightD(λ(x:ℝ).1-x,{d}),y)": "λ(y:{y:ℝ | y≠0}). (0:ℝ)",
        "λ(y:ℝ).massD(weightD(λ(x:ℝ).[x=y],{d}))": "λ(y:ℝ). [y=0]·(2/3)+[y=1]·(1/3)",
        "λ(t:ℝ→ℝ).massD(weightD(t,{d}))": "λ(t:ℝ→ℝ). t(0)·(2/3)+t(1)·(1/3)",
    }),
    "tree-mean": (EXAMPLES / "tree-mean.psi", {MASS: "1/3", atom(1): "1/3"}),
    "lambda-crash": (ROOT / "test" / "lambdaCrash.psi", {MASS: "0"}),
    "lambda-ite": (ROOT / "test" / "lambdaIte.psi", {MASS: "1/6"}),
    "recursive-entry": (EXAMPLES / "recursive-entry.psi", {MASS: "1", atom(7): "1"}),
    "ranked-array-odd": (EXAMPLES / "ranked-array-odd.psi", {MASS: "0"}),
    "sym-gaussian-primitive": (EXAMPLES / "sym-gaussian-primitive.psi", {MASS: "1", atom("sqrt(π)/2"): "1"}),
    "sym-mu-formal": (EXAMPLES / "sym-mu-formal.psi", {MASS: "1", atom(7): "1"}),
    "indexed-literal": (EXAMPLES / "indexed-literal.psi", {MASS: "1", atom(8): "1/2", atom(18): "1/2"}),
    "indexed-literal-domain": (EXAMPLES / "indexed-literal-domain.psi", {MASS: "1", atom(2): "1"}),
    "indexed-lazy": (EXAMPLES / "indexed-lazy.psi", {MASS: "1", atom(7): "1"}),
    "indexed-iverson": (EXAMPLES / "indexed-iverson.psi", {MASS: "1", atom(0): "1"}),
    "indexed-zero-extension": (EXAMPLES / "indexed-zero-extension.psi", {MASS: "1", atom(0): "1"}),
    "indexed-opaque-extension": (EXAMPLES / "indexed-opaque-extension.psi", {"defined({d})": "false"}),
    "indexed-matrix": (EXAMPLES / "indexed-matrix.psi", {MASS: "1", atom(56): "1"}),
    "dependent-vector-return": (EXAMPLES / "dependent-vector-return.psi", {MASS: "1", atom(7): "1/2", atom(8): "1/2"}),
    "conditional-vector-return": (EXAMPLES / "conditional-vector-return.psi", {MASS: "3/4", atom(1): "3/8", atom(8): "1/8", atom(14): "1/4"}),
    "checked-derivative": (EXAMPLES / "checked-derivative.psi", {MASS: "1", atom("3/2"): "1"}),
    "piecewise-derivative": (EXAMPLES / "piecewise-derivative.psi", {MASS: "1", atom(2): "1"}),
    "polynomial-derivative-corner": (EXAMPLES / "polynomial-derivative-corner.psi", {MASS: "undefined(ℝ)"}),
    "mixture-derivative": (EXAMPLES / "mixture-derivative.psi", {MASS: "1", atom(6): "1/2", atom(18): "1/2"}),
    "polynomial-derivative": (EXAMPLES / "polynomial-derivative.psi", {MASS: "1", atom(23): "1/2", atom(-1): "1/2"}),
    "translated-coordinate": (EXAMPLES / "translated-coordinate.psi", {MASS: "1", atom(17): "1"}),
    "dynamic-vector-map": (EXAMPLES / "dynamic-vector-map.psi", {MASS: "1", atom(8): "1/2", atom(4): "1/8", atom(5): "1/4", atom(6): "1/8"}),
    "dynamic-range-map": (EXAMPLES / "dynamic-range-map.psi", {MASS: "1", atom(8): "1/2", atom(1): "1/8", atom(2): "1/4", atom(3): "1/8"}),
    "strided-vector-map": (EXAMPLES / "strided-vector-map.psi", {MASS: "1", atom(12): "1/2", atom(35): "1/2"}),
    "empty-vector-map": (EXAMPLES / "empty-vector-map.psi", {MASS: "1/2", atom(0): "1/2"}),
    "vector-producer": (EXAMPLES / "vector-producer.psi", {MASS: "1", atom(7): "1/2", atom(0): "1/4", atom(2): "1/4"}),
    "vector-producer-effects": (EXAMPLES / "vector-producer-effects.psi", {MASS: "1", atom(10): "1/2", atom(12): "1/2"}),
    "recursive-vector-producer": (EXAMPLES / "recursive-vector-producer.psi", {MASS: "1", atom(3): "1"}),
    "recursive-prefix": (EXAMPLES / "recursive-prefix.psi", {MASS: "1", atom(2): "1/2", atom(5): "1/2"}),
    "recursive-vector-retry": (EXAMPLES / "recursive-vector-retry.psi", {MASS: "1", atom(4): "1", atom(9): "0"}),
    "indexed-prefix": (EXAMPLES / "indexed-prefix.psi", {MASS: "3/4", atom(0): "1/2", atom(34): "1/4"}),
    "dependent-vector-update": (EXAMPLES / "dependent-vector-update.psi", {MASS: "1", atom(5): "1/2", atom(7): "1/2"}),
    "dependent-vector-bounds": (EXAMPLES / "dependent-vector-bounds.psi", {MASS: "1/2", atom(5): "1/2"}),
    "mutable-runtime-vector": (EXAMPLES / "mutable-runtime-vector.psi", {MASS: "1", atom(2): "1/2", atom(19): "1/2"}),
    "mutable-runtime-vector-bounds": (EXAMPLES / "mutable-runtime-vector-bounds.psi", {MASS: "1/2", atom(6): "1/2"}),
    "runtime-vector": (EXAMPLES / "runtime-vector.psi", {MASS: "1", atom(5): "1/2", atom(0): "1/4", atom(3): "1/4", atom(1): "0"}),
    "runtime-vector-error": (EXAMPLES / "runtime-vector-error.psi", {MASS: "0"}),
    "index-range": (EXAMPLES / "index-range.psi", {MASS: "1", atom(5): "1"}),
    "index-range-rebound": (EXAMPLES / "index-range-rebound.psi", {MASS: "0"}),
    "conditional-receiver": (EXAMPLES / "conditional-receiver.psi", {MASS: "1", atom(3): "1/2", atom(9): "1/2"}),
    "receiver-cycle": (EXAMPLES / "receiver-cycle.psi", {MASS: "1", atom(4): "1"}),
    "recursive-receiver": (EXAMPLES / "recursive-receiver.psi", {MASS: "1", atom(3): "1"}),
    "recursive-record": (EXAMPLES / "recursive-record.psi", {MASS: "1", atom(3): "1/2", atom(8): "1/2"}),
    "recursive-record-error": (EXAMPLES / "recursive-record-error.psi", {MASS: "0"}),
    "recursive-tree-sum": (EXAMPLES / "recursive-tree-sum.psi", {MASS: "1", atom(12): "1"}),
    "recursive-tree-draw": (EXAMPLES / "recursive-tree-draw.psi", {MASS: "1", atom(1): "1/2", atom(2): "1/4", atom(7): "1/4"}),
    "recursive-record-siblings": (EXAMPLES / "recursive-record-siblings.psi", {MASS: "1", atom(38): "1"}),
    "mutual-record": (EXAMPLES / "mutual-record.psi", {MASS: "1", atom(7): "1"}),
    "local-generic-record": (EXAMPLES / "local-generic-record.psi", {MASS: "1", atom(10): "1/2", atom(16): "1/2"}),
    "generic-record": (EXAMPLES / "generic-record.psi", {MASS: "1", atom(4): "1"}),
    "generic-recur": (EXAMPLES / "generic-recur.psi", {MASS: "1", atom(8): "1"}),
    "polymorphic-callback": (EXAMPLES / "polymorphic-callback.psi", {MASS: "1", atom(6): "1"}),
    "generic-choice": (EXAMPLES / "generic-choice.psi", {MASS: "1", atom(3): "1/2", atom(17): "1/2", atom(7): "0", atom(13): "0"}),
    "ranked-array-even": (EXAMPLES / "ranked-array-even.psi", {MASS: "1", atom(0): "1"}),
    "ranked-three": (EXAMPLES / "ranked-three.psi", {MASS: "0"}),
    "ranked-component": (EXAMPLES / "ranked-component.psi", {atom(7): "1"}),
    "ranked-lex": (EXAMPLES / "ranked-lex.psi", {MASS: "0"}),
    "ranked-guard": (EXAMPLES / "ranked-guard.psi", {MASS: "0"}),
    "ranked-order": (EXAMPLES / "ranked-order.psi", {MASS: "0"}),
    "inspection-callback": (EXAMPLES / "inspection-callback.psi", {MASS: "3/4", atom(7): "3/4"}),
    "inspection-distribution": (EXAMPLES / "inspection-distribution.psi", {MASS: "3/4", atom(7): "3/4"}),
    "inspection-row": (EXAMPLES / "inspection-row.psi", {MASS: "3/4", atom(5): "3/4"}),
    "inspection-fixed-boundary": (EXAMPLES / "inspection-fixed-boundary.psi", {MASS: "1/2", atom(7): "1/2"}),
    "inspection-least-threshold": (EXAMPLES / "inspection-least-threshold.psi", {MASS: "0", atom(7): "0"}),
    "inspection-rational": (EXAMPLES / "inspection-rational.psi", {MASS: "1/2", atom("-1/2"): "1/2"}),
    "ranked-stride": (EXAMPLES / "ranked-stride.psi", {MASS: "1", atom(0): "1"}),
    "ranked-halving": (EXAMPLES / "ranked-halving.psi", {MASS: "1", atom(0): "1"}),
    "ranked-array-stride": (EXAMPLES / "ranked-array-stride.psi", {MASS: "0"}),
    "positive-inspection": (EXAMPLES / "positive-inspection.psi", {MASS: "1/2", atom(7): "1/2"}),
    "inspection-unique": (EXAMPLES / "inspection-unique.psi", {MASS: "3/4", atom(7): "3/4", atom(3): "0"}),
    "inspection-comparable": (EXAMPLES / "inspection-comparable.psi", {MASS: "1/2", atom(7): "1/2"}),
    "positive-empty": (EXAMPLES / "positive-empty.psi", {MASS: "0"}),
    "continuous-retry-callback": (EXAMPLES / "continuous-retry-callback.psi", {MASS: "1", MEAN: "3"}),
    "retry-accepted-sample": (EXAMPLES / "retry-accepted-sample.psi", {
        "{d}": "Λ(x:ℝ). if x<1/2 then [0≤x∧x≤1]·λ[x] else 0",
        MASS: "1/2", MEAN: "1/8", "densityAtD({d},1/2)": "0",
        "λ(y:ℝ).densityAtD({d},y)": "λ(y:ℝ). [y<1/2∧0≤y]",
    }),
    "retry-shifted-uniform": (EXAMPLES / "retry-shifted-uniform.psi", {
        MASS: "1", "densityAtD({d},2)": "1", "densityAtD({d},3)": "1", "densityAtD({d},0)": "0",
    }),
    "continuous-retry": (EXAMPLES / "continuous-retry.psi", {
        MASS: "1", MEAN: "1/2", "densityAtD({d},0)": "1", "densityAtD({d},1)": "1", "densityAtD({d},2)": "0",
    }),
    "continuous-retry-error": (EXAMPLES / "continuous-retry-error.psi", {
        MASS: "1/2", MEAN: "1/4", "densityAtD({d},0)": "1/2",
    }),
    "infer-error-ratio": (EXAMPLES / "infer-error-ratio.psi", {MASS: "1", atom("1/2"): "1"}),
    "infer-error-zero": (EXAMPLES / "infer-error-zero.psi", {MASS: "0"}),
    "ranked-odd": (EXAMPLES / "ranked-odd.psi", {MASS: "0"}),
    "ranked-even": (EXAMPLES / "ranked-even.psi", {MASS: "1", atom(0): "1"}),
    "retry": (EXAMPLES / "retry.psi", {MASS: "1", atom(7): "1"}),
    "retry-callback": (EXAMPLES / "retry-callback.psi", {MASS: "1", atom(7): "1"}),
    "divergent-bind": (EXAMPLES / "divergent-bind.psi", {MASS: "1/2", atom(4): "1/2"}),
    "partial-divergence": (EXAMPLES / "partial-divergence.psi", {MASS: "1/2", atom(3): "1/2"}),
    "step-success": (EXAMPLES / "step-success.psi", {MASS: "0", atom(0): "0"}),
    "step-error": (EXAMPLES / "step-error.psi", {MASS: "1", atom(0): "1"}),
    "while-return": (EXAMPLES / "while-return.psi", {MASS: "1", atom(6): "1"}),
    "range-repeat": (EXAMPLES / "range-repeat.psi", {MASS: "1", atom(6): "1/4", atom(7): "1/2", atom(8): "1/4"}),
    "while-state": (EXAMPLES / "while-state.psi", {MASS: "1", atom(6): "1"}),
    "geometric-while": (
        EXAMPLES / "geometric-while.psi",
        {
            MASS: "1", atom(0): "1/2", atom(1): "1/4", MEAN: "1",
            "λ(k:ℕ).massD(weightD(λ(x:ℝ).[x=(k:ℝ)],{d}))": "λ(k:ℕ). (1/2·(1/2)^k:ℝ)",
        },
    ),
    "joint-mixture": (EXAMPLES / "joint-mixture.psi", {MASS: "1", atom(2): "1/3", atom(7): "2/3", atom(99): "0"}),
    "joint-sample": (EXAMPLES / "joint-sample.psi", {MASS: "1", atom(0): "1/2", atom(1): "0", atom(2): "1/2"}),
    "checked-division": (EXAMPLES / "checked-division.psi", {MASS: "1/2", atom(1): "1/2"}),
    "slice-bounds": (EXAMPLES / "slice-bounds.psi", {MASS: "1/2", atom(8): "1/2"}),
    "compound-index": (EXAMPLES / "compound-index.psi", {MASS: "1", atom(3): "1/2", atom(21): "1/2", atom(2): "0", atom(31): "0"}),
    "vector-zero": (EXAMPLES / "vector-zero.psi", {MASS: "0", atom(42): "0"}),
    "vector-draws": (EXAMPLES / "vector-draws.psi", {MASS: "1", atom(0): "1/8", atom(2): "1/4", atom(4): "1/4", atom(6): "1/4", atom(8): "1/8"}),
    "csv-array": (ROOT / "test" / "array.psi", {MASS: "1", atom(9): "1/2", atom(10): "1/2"}),
    "csv-observation": (EXAMPLES / "csv-observation.psi", {MASS: "1", atom("-3/10"): "1/2", atom(2): "1/2"}),
    "array-closure": (EXAMPLES / "array-closure.psi", {MASS: "1", atom(7): "1"}),
    "branch-state": (EXAMPLES / "branch-state.psi", {MASS: "1/2", atom(5): "1/4", atom(7): "1/4", atom(19): "0"}),
    "assert-observe": (EXAMPLES / "assert-observe.psi", {MASS: "1/4", atom(5): "1/4"}),
    "infer-sample-error": (EXAMPLES / "infer-sample-error.psi", {MASS: "1/2", atom(3): "1/2"}),
    "infer-sample-observe": (EXAMPLES / "infer-sample-observe.psi", {MASS: "1", atom(9): "1"}),
    "expectation": (EXAMPLES / "expectation.psi", {MASS: "1", atom("1/2"): "1"}),
    "query-nested": (EXAMPLES / "query-nested.psi", {atom("1/2"): "1"}),
    "query-loop-sites": (EXAMPLES / "query-loop-sites.psi", {atom(1): "1"}),
    "query-loop-mixed": (EXAMPLES / "query-loop-mixed.psi", {atom(1): "1"}),
    "query-repeat": (EXAMPLES / "query-repeat.psi", {MASS: "1", atom(1): "1"}),
    "query-zero-visits": (EXAMPLES / "query-zero-visits.psi", {atom(3): "1"}),
    "query-loop-exit": (EXAMPLES / "query-loop-exit.psi", {MASS: "1", atom("1/2"): "1/2", atom(1): "1/2"}),
    "query-branch": (EXAMPLES / "query-branch.psi", {MASS: "1", atom(0): "1/2", atom("5/4"): "1/2"}),
    "query-prefix": (EXAMPLES / "query-prefix.psi", {MASS: "1/2", atom(1): "1/2"}),
    "query-short": (EXAMPLES / "query-short.psi", {MASS: "1", atom(0): "1/2", atom(1): "1/2"}),
    "query-mutation": (EXAMPLES / "query-mutation.psi", {MASS: "1", atom(1): "1/2", atom(3): "1/2"}),
    "conditional-expectation": (EXAMPLES / "conditional-expectation.psi", {MASS: "1/2", atom(1): "1/2"}),
    "marginal": (EXAMPLES / "marginal.psi", {MASS: "1", atom(1): "1/2"}),
    "curried-capture": (EXAMPLES / "curried-capture.psi", {MASS: "1", atom(3): "1"}),
    "returned-closure": (EXAMPLES / "returned-closure.psi", {MASS: "1", atom(1): "1"}),
    "nested-record-draws": (ROOT / "test" / "nestedDat.psi", {
        MASS: "1", "massD(weightD(λ(p:ℝ^2).[get(p,0)=1∧get(p,1)=1],{d}))": "1/6",
    }),
    "nested-record": (EXAMPLES / "nested-record.psi", {MASS: "1", atom(233): "1"}),
    "local-record": (EXAMPLES / "local-record.psi", {MASS: "1", atom(264): "1"}),
    "record-capture": (ROOT / "test" / "closureCaptureDat.psi", {MASS: "1", "massD(weightD(λ(p:ℝ^2).[get(p,0)=3∧get(p,1)=3],{d}))": "1"}),
    "record-pattern": (EXAMPLES / "record-pattern.psi", {MASS: "1", atom(32): "1/2", atom(33): "1/2"}),
    "mutable-method": (EXAMPLES / "mutable-method.psi", {MASS: "1", atom(435): "1/2", atom(468): "1/2"}),
    "mutable-location": (EXAMPLES / "mutable-location.psi", {MASS: "1", atom(407): "1/2", atom(413): "1/2"}),
    "method-capture": (EXAMPLES / "method-capture.psi", {MASS: "1", atom(1): "1/2", atom(2): "1/2"}),
    "mutual-retry": (EXAMPLES / "mutual-retry.psi", {
        MASS: "1", atom(0): "2/3", atom(1): "1/3", atom(2): "0",
    }),
    "mutual-recursion": (
        EXAMPLES / "mutual-recursion.psi",
        {MASS: "1", atom(0): "1/2", atom(1): "1/2"},
    ),
    "sum-uniform": (ROOT / "test" / "add_uniform.psi", {
        MASS: "1", MEAN: "1", SECOND: "7/6", "densityAtD({d},1)": "1", "densityAtD({d},2)": "0",
    }),
    "sum-three-uniform": (ROOT / "test" / "add_uniform2.psi", {
        MASS: "1", MEAN: "3/2", SECOND: "5/2", "densityAtD({d},1)": "1/2",
    }),
    "sum-four-uniform": (ROOT / "test" / "add_uniform3.psi", {
        MASS: "1", MEAN: "2", SECOND: "13/3", "densityAtD({d},2)": "2/3",
    }),
    "sum-gauss": (ROOT / "test" / "add_gauss.psi", {MASS: "1", MEAN: "3", SECOND: "14"}),
    # The last three bindings in manyAdds reuse draws. The squared coefficients
    # sum to 17² + 18² + 11² + 12² + 5² + 15².
    "shared-gauss": (ROOT / "test" / "manyAdds.psi", {MASS: "1", MEAN: "0", SECOND: "1128"}),
    # At zero the inner map u ↦ x*u is constant for x = 0. The pointwise
    # observer requires every row, even an exceptional row, to be defined.
    "product-uniform": (ROOT / "test" / "mult_uniform.psi", {
        MASS: "1", MEAN: "1/4", SECOND: "1/9",
        "densityAtD({d},0)": "undefined(ℝ)", "densityAtD({d},1/2)": "log(2)",
        "densityAtD({d},1)": "0", "densityAtD({d},2)": "0",
    }),
    "product-three-uniform": (ROOT / "test" / "mult_uniform2.psi", {MASS: "1", MEAN: "1/8", SECOND: "1/27"}),
    "product-reflected": (ROOT / "test" / "mult_uniform6.psi", {
        MASS: "1", MEAN: "-1/4", "densityAtD({d},0)": "undefined(ℝ)",
        "densityAtD({d},1/2)": "0", "densityAtD({d},-1/2)": "log(2)",
    }),
    "nested-uniform": (ROOT / "test" / "uniform_nested2.psi", {MASS: "1", MEAN: "1/16", SECOND: "1/81"}),
    # The active root at zero has zero derivative. Negative targets have
    # no roots, and the regular root at the right endpoint is counted.
    "square-uniform": (ROOT / "test" / "square_uniform.psi", {
        MASS: "1", MEAN: "1/3", SECOND: "1/5",
        "densityAtD({d},0)": "undefined(ℝ)", "densityAtD({d},-1)": "0",
        "densityAtD({d},1/4)": "1", "densityAtD({d},1)": "1/2",
    }),
    "product-shared": (ROOT / "test" / "tt4.psi", {MASS: "1", MEAN: "25/3", SECOND: "125"}),
    "closure-capture": (
        ROOT / "test" / "closureCapture.psi",
        {MASS: "1", atom(1): "1/4", atom(2): "1/4", atom(3): "1/2"},
    ),
}

# The higher-order step maps sure success to sure failure and vice versa.
# Passing itself as the callback has no distribution-valued fixed point.
REJECTIONS = {
    "sample-empty": (EXAMPLES / "sample-empty.psi", "expected a sampleFrom signature"),
    "sample-arity": (EXAMPLES / "sample-arity.psi", "expected 2 additional arguments to sampleFrom"),
    "sample-duplicate": (EXAMPLES / "sample-duplicate.psi", "duplicate sampleFrom variable 'x'"),
    "cobserve-joint-replaced": (EXAMPLES / "cobserve-joint-replaced.psi", "fresh continuous coordinate"),
    "cobserve-replaced-infer": (EXAMPLES / "cobserve-replaced-infer.psi", "fresh continuous coordinate"),
    "indexed-self-bound": (EXAMPLES / "indexed-self-bound.psi", "independent of its index"),
    "indexed-unbound": (EXAMPLES / "indexed-unbound.psi", "free variable in indexed sampleFrom literal"),
    "cobserve-random-critical": (EXAMPLES / "cobserve-random-critical.psi", "fresh continuous coordinate"),
    "cobserve-replaced-input": (EXAMPLES / "cobserve-replaced-input.psi", "fresh continuous coordinate"),
    "cobserve-recursive-input": (EXAMPLES / "cobserve-recursive-input.psi", "recursive observation needs a regular fibre"),
    "cobserve-recursive-scale": (EXAMPLES / "cobserve-recursive-scale.psi", "fresh continuous coordinate"),
    "cobserve-pole": (EXAMPLES / "cobserve-pole.psi", "fresh continuous coordinate"),
    "cobserve-corner": (EXAMPLES / "cobserve-corner.psi", "fresh continuous coordinate"),
    "cobserve-reassigned": (EXAMPLES / "cobserve-reassigned.psi", "fresh continuous coordinate"),
    "ranked-array-same": (EXAMPLES / "ranked-array-same.psi", "cannot inspect an approximation"),
    "ranked-same": (EXAMPLES / "ranked-same.psi", "cannot inspect an approximation"),
    "cobserve-flat": (EXAMPLES / "cobserve-flat.psi", "fresh continuous coordinate"),
    "cobserve-latent": (EXAMPLES / "cobserve-callback.psi", "fresh continuous coordinate"),
    "joint-cycle": (EXAMPLES / "joint-cycle.psi", "cyclic coordinate sources"),
    "step-recursive": (EXAMPLES / "step-recursive.psi", "cannot inspect an approximation"),
    "ranked-component-same": (EXAMPLES / "ranked-component-same.psi", "cannot inspect an approximation"),
    "ranked-guard-rebound": (EXAMPLES / "ranked-guard-rebound.psi", "cannot inspect an approximation"),
    "ranked-order-weak": (EXAMPLES / "ranked-order-weak.psi", "cannot inspect an approximation"),
    "inspection-row-changed": (EXAMPLES / "inspection-row-changed.psi", "cannot inspect an approximation"),
    "ranked-stride-zero": (EXAMPLES / "ranked-stride-zero.psi", "cannot inspect an approximation"),
    "ranked-halving-zero": (EXAMPLES / "ranked-halving-zero.psi", "cannot inspect an approximation"),
    "positive-unanchored": (EXAMPLES / "positive-unanchored.psi", "cannot inspect an approximation"),
    "inspection-impossible": (EXAMPLES / "inspection-impossible.psi", "no subprobability fixed point"),
    "inspection-incomparable": (EXAMPLES / "inspection-incomparable.psi", "two incomparable fixed points"),
}

ERROR_MASS = {
    # The active critical point makes the observation undefined. The
    # projection onto errors binds that same partial distribution.
    "cobserve-critical": "undefined(ℝ)",
    "cobserve-normalized-excluded": "0",
    "cobserve-normalized-empty": "1",
    "cobserve-normalized-error": "1/2",
    "cobserve-quotient-error": "1/2",
    "cobserve-filtered-error": "1/2",
    "index-range-rebound": "1",
    "recursive-record-error": "1",
    "cobserve-independent-error": "1/2",
    "cobserve-prior-error": "1",
    "cobserve-callback-noise": "1/2",
    "cobserve-index-mixture": "1/2",
    "runtime-vector-error": "1",
    "conditional-vector-return": "1/4",
    "empty-vector-map": "1/2",
    "mutable-runtime-vector-bounds": "1/2",
    "indexed-prefix": "1/4",
    "indexed-opaque-extension": "undefined(ℝ)",
    "polynomial-derivative-corner": "undefined(ℝ)",
    "dependent-vector-bounds": "1/2",
    "cobserve-inverse-error": "1/2",
    "cobserve-index": "1/2",
    "cobserve-affine-error": "1",
    "cobserve-draws": "1/2",
    "cobserve-variance": "1/2",
    "cobserve-degenerate": "1/2",
    "ranked-array-odd": "1",
    "ranked-odd": "1",
    "ranked-three": "1",
    "ranked-lex": "1",
    "ranked-guard": "1",
    "ranked-order": "1",
    "inspection-callback": "1/4",
    "inspection-distribution": "1/4",
    "inspection-row": "1/4",
    "inspection-fixed-boundary": "1/2",
    "inspection-least-threshold": "1/4",
    "ranked-array-stride": "1",
    "positive-inspection": "1/2",
    "inspection-unique": "1/4",
    "continuous-retry-error": "1/2",
    "infer-error-zero": "1",
    "cobserve-mixture-error": "1/4",
    "cobserve-helper-error": "3/8",
    "query-prefix": "1/2",
    "cobserve-invalid": "1",
    "lambdaCrash": "1",
    "lambdaIte": "5/6",
    "slice-bounds": "1/2",
    "vector-zero": "1",
    "branch-state": "1/4",
    "step-success": "1",
    "assert-observe": "1/2",
    "checked-division": "1/2",
    "infer-sample-error": "1/2",
}


def checked(args, source=None, cwd=None):
    run = subprocess.run(args, input=source, text=True, encoding="utf-8",
                         capture_output=True, timeout=60, cwd=cwd)
    # The qsym REPL reports parse and type errors on stderr even when its
    # process exits successfully. Reject diagnostics on either frontend.
    if run.returncode or run.stderr.strip():
        raise ValueError(run.stderr.strip() or f"{args[0]} exited {run.returncode}")
    return run.stdout.splitlines()


def emit(psi, path, view):
    emitted = checked([psi, "--emit-qsym", view, path], cwd=ROOT)
    if len(emitted) != 1 or not emitted[0].strip():
        raise ValueError(f"expected one qsym expression, got {emitted!r}")
    return emitted[0]


def check_case(psi, qsym, path, observations, check_lean):
    if check_lean and path.stem == "polynomial-derivative":
        checked(["lake", "env", "lean", ROOT / "model" / "DerivativeLimits.lean"], cwd=ROOT / "qsym" / "lean")
    if check_lean and "derivative" in path.stem:
        with tempfile.TemporaryDirectory() as directory:
            proof = Path(directory) / "Derivative.lean"
            checked([psi, "--raw", "--lean", proof, path], cwd=ROOT)
    if check_lean and path.stem == "recursive-record":
        checked(["lake", "env", "lean", ROOT / "model" / "RecursiveRecordPaths.lean"], cwd=ROOT / "qsym" / "lean")
    term = emit(psi, path, "--success")
    error = emit(psi, path, "--error-mass")
    queries = [":type " + term] + [template.format(d=term) for template in observations]
    repl = [qsym]
    actual = checked(repl, "\n".join([*queries, error]) + "\n")
    expected_error = ERROR_MASS.get(path.stem, "0")
    outcome = {"boolean-walk": "𝔹", "cobserveCycle": "𝔹", "lambdaCrash": "Empty", "lambdaIte": "Unit", "closureCaptureDat": "ℝ^2", "nestedDat": "ℝ^2"}.get(path.stem, "ℝ")
    expected = [f"Distribution({outcome})", *observations.values(), expected_error]
    if actual != expected:
        raise ValueError(f"expected {expected} for type and {list(observations)}, got {actual}")

    if path.stem in {"retry", "retry-callback", "assert-observe", "joint-sample", "csv-observation", "cobserveSquare", "cobserveCube", "cobserveArgument", "cobserve-helper-error", "cobserve-retry-callback", "recursive-closure-exit"}:
        # Exercise the ordinary CLI as well as scalar observations. Knowing
        # the total mass alone would allow a residual fixed point to pass.
        with tempfile.TemporaryDirectory() as directory:
            proof = Path(directory) / "Certificate.lean"
            normal = checked([psi, "--success", "--lean-qsym", proof, path])
            if normal != checked([psi, "--success", path]):
                raise ValueError("enabling proof export changed the normal form")
            if path.stem.startswith("retry") and normal not in (["δ(7:ℝ)"], ["δ(7)"]):
                raise ValueError(f"expected the point mass at 7, got {normal}")
            if path.stem in {"cobserve-retry-callback", "recursive-closure-exit"} and any(op in normal[0] for op in ("μ", "∫", "bindD(", "maskedGraphD(")):
                raise ValueError(f"expected a finite atomic distribution, got {normal}")
            source = proof.read_text(encoding="utf-8")
            code = "\n".join(line.split("--", 1)[0] for line in source.splitlines())
            if not code.strip() or re.search(r"\b(?:by|sorry|admit)\b", code):
                raise ValueError("expected a tactic-free Lean proof of the simplification")
            if check_lean:
                result = subprocess.run(["lake", "env", "lean", proof], cwd=ROOT / "qsym" / "lean",
                                        text=True, encoding="utf-8", capture_output=True, timeout=60)
                if result.returncode:
                    raise ValueError((result.stdout + result.stderr).strip() or "Lean checking failed")


DEEP_CONTINUATIONS = {
    "symbolic-truncated-poisson": (ROOT / "test" / "ppaml" / "trunc-poisson.psi", "ℝ→Distribution(ℤ)"),
    "truncated-gaussian-literal": (ROOT / "test" / "approximate" / "truncated" / "truncgaus2.psi", "Distribution(ℝ)"),
    "snails": (ROOT / "test" / "snails.psi", "Distribution(ℤ)"),
    "multivariate-gaussian-array": (ROOT / "test" / "multiGauss.psi", "Distribution(ℝ^2)"),
    "multivariate-gaussian-vector": (ROOT / "test" / "multiGaussVec.psi", "Distribution(ℝ^2)"),
    "query-nested-sites": (EXAMPLES / "query-nested-sites.psi", "Distribution(ℝ)"),
    "query-sibling-sites": (EXAMPLES / "query-sibling-sites.psi", "Distribution(ℝ)"),
    "coin-bias-continuations": (ROOT / "test" / "coin_bias.psi", "Distribution(ℝ)"),
    "dice-continuations": (ROOT / "test" / "dietest.psi", "Distribution(𝔹)"),
}


def check_deep_continuations(psi, qsym, path, expected_type):
    term = emit(psi, path, "--success")
    types = checked([qsym], ":type " + term + "\n")
    if types != [expected_type]:
        raise ValueError(f"expected {expected_type}, got {types}")


OPEN_OBSERVATIONS = {
    "cobserve-fixed-input": (EXAMPLES / "cobserve-fixed-input.psi", "1/4"),
    "cobserve-square-argument": (ROOT / "test" / "cobserveSquareArgument.psi", "exp(-1/2)/sqrt(2*π)"),
}


def check_open_observation(psi, qsym, path, positive_mass):
    term, = checked([psi, "--emit-qsym", path], cwd=ROOT)
    normal, error = checked([psi, path], cwd=ROOT)
    if not normal.startswith("p[x|c] = guard(c≠0,") or not error.startswith("Pr[error|c] = guard(c≠0,"):
        raise ValueError(f"expected a guarded law and error for the open kernel, got {normal}, {error}")
    if any(op in normal for op in ("∫", "bindD(", "maskedGraphD(")):
        raise ValueError(f"expected explicit inverse branches in the open kernel, got {normal}")
    at = lambda value: f"({term})(({value}:ℝ))"
    queries = [":type " + term, f"defined({at(0)})", f"massD({at(-1)})", f"massD({at(1)})={positive_mass}"]
    for root in [-1, 1]:
        queries.append(atom(root).format(d=at(1)) + f"=({positive_mass})/2")
    actual = checked([qsym], "\n".join(queries) + "\n")
    expected = ["ℝ→Distribution(ℝ)", "false", "0", "true", "true", "true"]
    if actual != expected:
        raise ValueError(f"expected {expected} for the fixed-input kernel, got {actual}")


def check_symbolic_parameters(psi, qsym):
    cases = [
        (ROOT / "test" / "typeAnnotation.psi", 7, 7),
        (EXAMPLES / "symbolic-parameters.psi", 115, None),
    ]
    for path, positive, negative in cases:
        term = emit(psi, path, "--success")
        error = emit(psi, path, "--error-mass")
        pos = f"({term})((3:ℝ))((4:ℝ))"
        neg = f"({term})((11:ℝ))((-4:ℝ))"
        observations = [atom(positive).format(d=pos),
                        atom(negative).format(d=neg) if negative is not None else MASS.format(d=neg),
                        f"({error})((11:ℝ))((-4:ℝ))"]
        expected = ["1", "1", "0"] if negative is not None else ["1", "0", "1"]
        actual = checked([qsym], "\n".join(observations) + "\n")
        if actual != expected:
            raise ValueError(f"{path.name} expected parameterized observations {expected}, got {actual}")


    path = ROOT / "test" / "liftSymbolic.psi"
    term, = checked([psi, "--emit-qsym", path], cwd=ROOT)
    normal, = checked([qsym], term + "\n")
    if not re.fullmatch(r"λ\(\w+:ℝ\)\. δ\(6(?::ℝ)?\)", normal):
        raise ValueError(f"expected the constant third derivative of x³, got {normal}")

    # PSI ?rate, the literal's rate and its sym_rate parameter are all distinct.
    path = EXAMPLES / "literal-parameters.psi"
    term, error = (emit(psi, path, view) for view in ("--success", "--error-mass"))
    args = "((1:ℝ))((2:ℝ))((3:ℝ))"
    target = f"({term}){args}"
    actual = checked([qsym], atom(112).format(d=target) + f"\n({error}){args}\n")
    if actual != ["1", "0"]:
        raise ValueError(f"unexpected shadowed literal parameter observations: {actual}")


def check_branch_growth(psi, qsym):
    step = "if flip(1/2) { x += 1; } else { x += 2; }"
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "branches.psi"
        sizes = []
        for count in (5, 10, 15):
            body = "\n".join([step] * count)
            path.write_text(f"def main(): ℕ {{ x := 2;\n{body}\nreturn x + 123457; }}\n",
                            encoding="utf-8")
            term = emit(psi, path, "--success")
            if term.count("123457") != 1:
                raise ValueError("the emitted conditional duplicates its common continuation")
            sizes.append(len(term.encode("utf-8")))
        if sizes[-1] > 4 * sizes[0]:
            raise ValueError(f"5, 10, and 15 conditionals emitted {sizes} bytes")

        # The AST visitor must descend into each else branch once. Deep
        # else-if chains otherwise repeatedly traverse the same descendants.
        branches = " else ".join(f"if x=={i} {{ y={i + 1}; }}" for i in range(14))
        path.write_text(f"def main(x:ℝ):ℝ {{ y:=0; {branches} else {{ y=0; }} return y; }}")
        [term] = checked([psi, "--emit-qsym", path])
        result = checked([qsym], f"massD(weightD(λ(y:ℝ).[y=14],({term})(13)))\n")
        if result != ["1"]:
            raise ValueError(f"wrong value at the final else-if branch: {result}")



def check_rejection(psi, path, diagnostic):
    run = subprocess.run([psi, "--emit-qsym", path], cwd=ROOT, text=True,
                         encoding="utf-8", capture_output=True, timeout=60)
    if (run.returncode != 1 or run.stdout.strip() or diagnostic not in run.stderr
            or "core.exception." in run.stderr):
        raise ValueError(f"expected rejection mentioning {diagnostic!r}, got {run.stderr!r}")


def check_recursion_stages(psi, qsym):
    for name, view, values in [
        ("step-recursive", "--error-mass", ["0", "1", "0", "1"]),
        ("geometric-while", "--success", ["0", "1/2", "3/4", "7/8"]),
        ("staged-loop", "--success", ["0", "1/2", "3/4", "7/8"]),
        ("dependent-vector-return", "--success", ["0", "1/2", "3/4", "7/8"]),
        ("recursive-vector-producer", "--success", ["0", "1/2", "3/4", "7/8"]),
        ("recursive-vector-retry", "--success", ["0", "1/2", "3/4", "7/8"]),
        ("recursive-prefix", "--success", ["0", "0", "1/2", "1"]),
    ]:
        term, = checked([psi, "--emit-qsym", "--stages", view, EXAMPLES / f"{name}.psi"])
        applications = [f"({term})({n})" for n in range(len(values))]
        if view == "--success":
            applications = [f"massD({e})" for e in applications]
        actual = checked([qsym], "\n".join(applications) + "\n")
        if actual != values:
            raise ValueError(f"{name} expected stages {values}, got {actual}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--psi", type=Path, default=ROOT / "psi")
    parser.add_argument("--qsym", type=Path, default=ROOT / "qsym" / "build" / "qsym")
    parser.add_argument("--check-lean", action="store_true", help="kernel-check the recursive and assertion certificates with Lake")
    parser.add_argument("cases", nargs="*", help="case names (all by default)")
    args = parser.parse_args()
    failures = 0
    names = [*CASES, *REJECTIONS, *DEEP_CONTINUATIONS, *OPEN_OBSERVATIONS, "branch-growth", "recursion-stages", "symbolic-parameters"]
    for case in args.cases or names:
        if case not in names:
            parser.error(f"unknown case {case!r}. Available: {', '.join(names)}")
        try:
            if case in DEEP_CONTINUATIONS:
                check_deep_continuations(args.psi.resolve(), args.qsym.resolve(), *DEEP_CONTINUATIONS[case])
            elif case in OPEN_OBSERVATIONS:
                check_open_observation(args.psi.resolve(), args.qsym.resolve(), *OPEN_OBSERVATIONS[case])
            elif case == "symbolic-parameters":
                check_symbolic_parameters(args.psi.resolve(), args.qsym.resolve())
            elif case == "recursion-stages":
                check_recursion_stages(args.psi.resolve(), args.qsym.resolve())
            elif case == "branch-growth":
                check_branch_growth(args.psi.resolve(), args.qsym.resolve())
            elif case in REJECTIONS:
                check_rejection(args.psi.resolve(), *REJECTIONS[case])
            else:
                check_case(args.psi.resolve(), args.qsym.resolve(),
                           *CASES[case], check_lean=args.check_lean)
            print(f"PASS {case}")
        except (OSError, ValueError, subprocess.TimeoutExpired) as error:
            print(f"FAIL {case}: {error}", file=sys.stderr)
            failures += 1
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
