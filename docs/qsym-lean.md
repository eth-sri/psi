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
  include the density and the parameter checks. When a helper starts by
  applying `cobserve` to a fresh real argument, `cobserveAt` keeps the
  argument's law available at the observation. The helper's remaining
  statements appear as a local function of the observed value. See
  [an example with two calls](../test/qsym/cobserve-helper-expression.psi).
  The density and normalization proofs are in qsym.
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

A source-level `Expectation` in a checked program evaluates its argument
on each visit. The checked summary fails if the joint distribution of
successful visits has mass zero. This check matters even on paths with
weight zero, where a strict continuation could otherwise attempt to use
a missing value. The check preserves undefined joints and undefined masses.
It also preserves the weight of every visit, so a zero-weight failure
adds no error mass. For an example see `test/qsym/query-zero-visit.psi`.

## Natural recursion and dependent results

The two Fibonacci examples below have the same distribution. In
`fibonacci.psi` the false branch of `n≤1` proves that both differences
are natural. In `fibonacciChecked.psi` the explicit `sub` retains its
runtime failure check. Compare their source definitions and their qsym inputs.

```sh
./psi --emit-qsym test/fibonacci.psi
./psi --lean Fib.lean test/fibonacci.psi
./psi --lean Checked.lean test/fibonacciChecked.psi
./test/runtests --jobs=2 --timeout=300 --lean=build/proofs \
  test/recursiveCoinTree.psi test/recursiveArgument.psi test/qsym/union-*.psi
```

PSI translates recursion to a distribution kernel. For a concrete input,
qsym can prove that a row of the successive approximations becomes constant
by using previously established rows. The replay checks each substitution
and its stabilization argument. It shares the proof for a repeated input.
Each sample of the resulting distribution is still a fresh draw. This handles
branching and nested calls when the reachable dependencies can be resolved.
Cycles need another argument, such as the finite absorption rules.

For a dependent union, the checker supplies a witness for each hidden
natural index. The translator pairs each witness with its payload. The
[source model](../model/PSIUnion.lean) models dependent rows and preserves
the order in which elements are evaluated. See `test/qsym/union-product.psi`
for a length with two hidden factors and `test/qsym/union-initializer.psi`
for an initializer whose failure must be preserved when reading the length.

For a checked program, `--error-mass` asks for the unnormalized error weight.
Its proof starts from the joint law. The default `--raw-error` query reports
the error fraction. See [benchmark certificates](benchmark-proofs.md) for
the per-query files and replay commands.

## Open entries

For `./psi --lean Equal.lean test/parameterized2.psi`, the source reads
the two real inputs from `ξ.real 0` and `ξ.real 1`. The theorem quantifies
over that environment. A guarded point requires both a defined test and a
unit-mass live branch. The inactive branch has zero mass and receives error
probability one under PSI's zero-evidence convention. `--presentation`
instead exports the entire function before applying any arguments.

Named placeholders are extra real parameters in sorted order before the
declared arguments. A helper can close over these parameters. In
`test/typeAnnotation.psi`, inspect the separate point expression in
`Atom.answer`. Its Dirac measure is the `displayed` endpoint. The
`reported` theorem proves normalization for the main entry and equality
on total tests for unnormalized queries such as `test/sum.psi`.

A local helper is a lexical Lean binding. In `test/closureCapture.psi`,
the helper sees the original coin even after a new binding shadows it.
For a literal branch with unreachable code, `literalBranch` requires Lean
to check the selected Boolean. Its companion theorem proves agreement with
the ordinary branch for every choice of the unused arm.

A `dat` value is a product of its fields in declaration order followed by
its lexical captures. The source displays each constructor initializer.
In `test/closureCaptureDat.psi` the local declaration saves the value of
`x` before reassignment. In `test/qsym/record-pattern.psi` the two field
writes share one evaluation of the right hand side. In
`test/qsym/method-capture.psi` the saved method uses the receiver as it
was when selected. Direct calls to a modifying method return a single
draw of its result and updated receiver, which is written back to the
selected variable. Records with recursive storage still require the
separate path encoding and are outside this source fragment.

A helper's ordinary parameters are values when its body runs. For example,
`test/nestedExpectation.psi` passes a sampled coin through two calls. The
inner expectation of the realized value returns that value. Averaging over
the caller's draw would yield a different distribution. The test preserves
the old Lebesgue answer in a comment for review.

## Current boundary

The embedding handles a subset of checked PSI entries with scalar or no arguments. Examples include
finite discrete draws including bounded integer intervals, sharing, branches,
function calls with explicit arguments, tuples, direct
Gaussian scores, bounded repeats, [constant integer ranges](../model/PSIRange.lean),
while loops, recursion, and unions with natural witnesses and vector
payloads. Comprehensions over [fixed vectors](../model/PSIIterator.lean) and
[runtime rows](../model/PSIUnion.lean) call the element function once per
entry in order. Runtime integer ranges support signed strides on half-open
intervals. General dependent types and arbitrary symbolic recursion lie
outside this fragment. Some higher-order, symbolic, array, inspection and observation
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
