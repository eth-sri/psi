# Checking PSI source and qsym results

Build PSI and its pinned qsym submodule. Build the Lean library once with the
toolchain selected by the submodule.

```sh
make
(cd qsym/lean && lake build QSym)
./psi --lean Coin.lean --expectation test/whileCoinGuard.psi
(cd qsym/lean && lake env lean ../../Coin.lean)
make test-source-proof
```

The PSI command runs Lean on a temporary file before installing the proof. With
an explicit `LEAN_PATH` it calls `lean` directly. Otherwise a source-tree build
uses `lake env lean` in `qsym/lean`. An unsuccessful export leaves the requested
file unchanged. Omit `--lean FILE` to run the same query without proof
generation. Use `--emit-qsym` to inspect the input to qsym and
`--presentation` to see the simplified presentation.

## What to read

Start with `source`, `answer` and, when present, `displayed`, `average` and
`errorProbability`. The large section between these definitions and the last
theorems is the generated replay of qsym reductions.

* `source` uses the PSI operations in [the model](../model/PSI.lean). The
  source writer walks the typed PSI tree separately from the qsym translator.
  It uses lexical binders for samples so a reference to a random variable
  reuses the same value. An undefined expression, a rejected path and a failed
  assertion are distinct. [Loops](../model/PSIRecursion.lean) pass updated
  variables to the continuation. [Continuous draws](../model/PSIContinuous.lean)
  include the density and the parameter checks.
* `translation` identifies evaluation of the source program with the input to
  the binding proof. For bounded repeats it also proves the auxiliary counter
  operations defined. `answer_eq` checks the separately printed qsym answer
  against the final proof node. `sourceSound` joins those facts with qsym's
  proof of simplification. The `--success` claim starts with the projection
  that discards error markers.
* `reported` states the relation between the original source law and the
  displayed law. A residual expression without a terminal report still has
  `sourceSound`. An expectation can also be established directly from two
  integrals. In that case look for `reportedError` and `expected` and do not
  infer that the full density was solved.
* By default, `expected` proves a conditional first moment and positive success mass.
  A checked result with both returns and errors normalizes the law by their
  joint mass and conditions the expectation on returns alone. A probe proof
  retains the reduction for an arbitrary scoring function. Checking a single
  moment would not determine the distribution.

* With `--nonormalize`, `reported` checks the original weights and
  `expected` proves the integral of the score over successful returns.
  A scalar observation uses the difference of masses for the error term.
* With `--pmf`, `displayed` still denotes a measure. The text renderer
  labels its singleton masses. The proof does not check the rendered text.

A full source proof starts **after parsing and type checking**. Check that
the Lean source expression faithfully encodes the supplied PSI. The kernel
checks the mathematical statements about those expressions. It does not
verify the D parser, type checker, name selection or terminal text renderer.
The two languages share qsym's distribution model and partial arithmetic.
The exported axiom checks allow Lean's standard propositional extensionality,
choice and quotient soundness. The tests edit individual endpoints and require
the corresponding theorem to fail.

## Which equality applies

A presentation can retain a zero-weight point that is observable by a partial
operation inside a program. Terminal observations therefore have explicit
equivalence relations.

| Relation | Claim |
| --- | --- |
| `TotalEq` | Equality of integrals of every total real-valued score, including agreement about definedness |
| `Normalized` | Positive original mass and `TotalEq` after dividing by that mass |
| `NestedNormalized` | Normalized outer observation for scores that respect equality of the inner laws |
| `BoundedEq` | Agreement on bounded measurable scores for the convolution laws, with unit mass checked by `conserved` |
| `MarkedBoundedEq` | Agreement on scores bounded and measurable on successful points, with an independent score for failure |
| `ConditionalMean` | The original first moment equals the positive success mass times the claimed mean |
| `RawIntegral` | The score integrates to the reported first moment without dividing by mass |
| `FailureMass` | The original mass minus the mass of successes equals the displayed error weight |
| `FailureShare` | The asserted error fraction follows from the joint and successful masses |

A zero-evidence result never uses a division by zero. PSI reports error
probability one by convention. The empty law is checked separately.
A marginal returned as a value retains the outer Dirac. Only the outer
distribution is normalized.

## Current boundary

The embedding handles a subset of closed, checked entries. Examples include
finite discrete draws including bounded integer intervals, sharing, branches,
function calls with explicit arguments, tuples, direct
Gaussian scores, constant-bound small repeats, while loops and simple
recursion. Some higher-order, symbolic, array, inspection and observation
constructs still lack a source bridge. An unsupported request fails explicitly.
`--lean-qsym FILE` exports the older qsym-only certificate and needs separate
checking. It gives no PSI source theorem.

For a frontend-independent example, use qsym itself.

```sh
make -C qsym UTIL_PARENT=..
qsym/build/qsym observe --expectation --lean Observation.lean \
  'addD(scaleD(1/4,δ(0)),scaleD(1/2,δ(3)))'
(cd qsym/lean && lake env lean ../../Observation.lean)
```

The standalone export begins with `original` and needs the separate Lean
check shown above. The PSI export invokes Lean itself.

The same observer can replay an emitted kernel without parsing PSI. For
checked programs that return success and failure markers, use `--markers`.
Run `make test-observer` to compare both command lines on the replay corpus.

```sh
term=$(./psi --emit-qsym test/walkObservedRetry.psi)
qsym/build/qsym observe --markers "$term"
qsym/build/qsym observe --markers --error "$term"
```
