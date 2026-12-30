# The PSI translation to qsym

A PSI expression of type `A` runs in an environment of already sampled
values. Its result is a qsym distribution. A PSI function is a value whose
application returns such a distribution. In particular, returning a function
or a distribution puts that value in a Dirac distribution. It does not call
the function or sample the returned distribution.

Each named symbolic parameter such as `?y` denotes the same real value in
every function that uses it. The emitted program takes one real argument per
parameter in lexicographic order before its ordinary arguments. Its success
and error projections take the same parameters. Free scalar names in a
`sampleFrom` kernel also denote whole-program real parameters. These follow
the `?` parameters in lexicographic order and have a separate scope. For
example, a kernel's free `rate`, an explicit kernel parameter named `rate`,
a PSI local `rate` and a PSI `?rate` each keep their own binding. With
`--stages`, the stage index precedes these arguments.

String literals use the finite-array representation with natural-valued Unicode
code points. A string can therefore pass through a closure without depending on
a compiler-internal name or a host pointer.

A fixed-size vector comprehension evaluates its element function from left to
right and collects each result in a tuple. A comprehension over a run-time array
uses a distribution-valued fixed point on the index and result array. Both
forms capture the enclosing values once. The constructor `vector(3, flip(1/2))`
samples one bit and places that same value in all three positions.

Single-output Dirac literals accept sym's finite index notation. This includes
array and vector tabulation `[i↦e](n)`, lookup `a@[i]`, `.length`, and sums
of the form `∑_i[0≤i]·[i<n]·e`. Index names have lexical scope. Tabulation
constructs a length/lookup pair for array results and a tuple for known-size
vector results. Sums evaluate the indexed expression at the natural indices
strictly below their bound. Asking for an array length or one entry leaves
the other entries unevaluated. A false Iverson factor masks its summand.
For scalar arrays of length below 32, sym materializes tuples and returns
zero on an out-of-range raw lookup. For longer arrays sym can inspect a
tabulation's original function outside its length. The finite PSI array
encoding only models the in-range entries, so a demanded out-of-range raw
lookup of such an array has a partial result.

The basic clauses below use `D(e)` for the translation of an expression and
omit explicit error outcomes. They implement the sequencing in Figure 5 of
the [λPSI paper](https://files.sri.inf.ethz.ch/website/papers/pldi20-lpsi.pdf).

| PSI operation | qsym translation |
| --- | --- |
| Return a value `v` | `δ(v)` |
| Evaluate `f(a)` | `bindD(D(f), λh. bindD(D(a), λx. h(x)))` |
| Assign `x := e` | Bind `D(e)` and translate the continuation with the resulting value for `x` |
| Branch on `e` | Bind `D(e)` and select the corresponding continuation |
| Observe `e` | Continue if the sampled condition holds. Otherwise return zero mass |
| Return a closure | Capture the values in its defining environment |
| Call a recursive function | Apply a distribution-valued fixed point to the evaluated argument |
| Run a while loop | Use a fixed point over the variables carried around the back edge. On a false condition run the code after the loop. An early return exits the function |

In a loop the condition is evaluated on every visit. A draw before the loop
stays shared across visits. These choices also apply when the loop state
contains functions. Concrete applications of PSI type abstractions can
specialize their argument and result types before qsym checks the term.

## Reading a terminal result

The PSI frontend sends qsym the translated program, including its
recursion, prelude primitives, assertions and observations. It never
chooses a probability law by recognizing a source program. The same
typed kernel is used for symbolic queries and for sampling. The
`--structural` option is retained for old scripts.

The qsym observer can collect literal trees or use a reduction under an
arbitrary scoring function. For example, calling `massD` on a distribution
weighted by this function exposes the contribution of each reachable
return in a finite absorbing process. The result must be linear in the
score before the observer can report a measure. A reduction for just the
constant score or identity score can answer a mass or expectation query
without determining a law.

For checked programs the normalization factor is the sum of return and
error weights. A conditional mean divides the first moment of return
values by their own weight. The raw first moment requested with
`--nonormalize` has no division. The [source proof guide](qsym-lean.md)
describes the relations used to certify these observations.

## Assertions and inference

When errors can be produced or observed, a checked result has type
`Distribution(Distribution(A))`. The inner distribution is a marker.
A success at `v` has marker `δ(v)` and an error has marker `zeroD(A)`.
Sequencing passes the payload of a success to the continuation, and passes
an error on as an error at the new result type. Thus returning a *value*
which is itself a zero distribution remains distinguishable from failing.
Observation rejection and nontermination contribute zero outer mass.

`infer` normalizes the outer distribution, including any error atoms.
The checked prelude reports an error for zero normalizing mass. The CLI
can project successes with `--success` or measure the error atoms with
`--error-mass`. When the translator can compile a program using only
ordinary values, it omits the marker layer.

## Fixed points and their domain

PSI emits qsym's `μ₀` (ASCII `mu0`). At a defined input, an unresolved
recursive call starts with zero mass. This matters for calls followed by
more computation. In `test/qsym/divergent-bind.psi`, adding one to the
result of an endless recursion still contributes zero mass, and the
terminating half of the program keeps its mass at four.

Sampling from an approximation and adding or scaling its results suffice
for many recursive programs. The qsym frontend checks how the approximation
is used. Reading its total mass to choose a branch requires more than a
positivity argument. In fact some well-typed PSI programs have no fixed
point in the usual space of subprobability distributions on outcomes.

In `test/qsym/observingStep.psi`, one half of a mixture always succeeds
and the other half runs the callback. Hence the mixture being normalized
has positive mass even for a diverging callback. The program returns a sure
error when the normalized error probability is zero, and otherwise returns
a sure success at zero. Those are its only two possible result distributions.
Applying the step to either of them produces the other. The regression suite
checks both substitutions as well as the rejection of the recursive program.

When a checked callback is an input parameter, its law is unknown.
The projected PSI result uses two coordinates of that input law.
`f(()).totalMass` counts all terminating markers including failures.
`f(()).errorMass` counts only the markers of mass zero. Both quantities
are unnormalized, so a rejected execution contributes to neither.
The Lean statement retains the corresponding mass and weighted mass
operations. These coordinates apply only to an external kernel. A local
draw or a computed score still has to be evaluated.

The symbolic entry points in `rankedInspection.psi` and
`rankedArrayInspection.psi` use a similar test at a smaller rank. For
a finite tree of positive Bernoulli choices with a marker on every
path, a nonzero error probability means some path produces a fault.
The decision depends only on this Boolean reading. A zero test or its
negation can therefore induce at most a two-cycle after the initial
row. The initial payload is kept separately if it differs. The proof
checks the transitions from the initial row and both recurrent rows,
then uses the actual subtraction or slice bounds to prove strict descent.
The open callback case uses the two partial readings directly, without
assuming a unit total or a fixed point.

For a candidate with error mass `e` and total mass `m`, the observed error
probability is `e/(1+m)`. The new error mass is one if `e=0`, and zero
otherwise. The theorem `no_fixed_point` in
`QSym.Distribution.RecursiveInspection` checks this obstruction for every
subprobability, including complete divergence.

The same Lean module explores sets of possible outcomes as a precision
domain. Applying the step to every candidate leaves just two alternatives,
certain success and certain error. Applying it again exchanges them. Their
total mass is exactly one. Membership expresses uncertainty about an entire
distribution and assigns no probability to either alternative. On a
singleton, ordinary application is recovered. Exact-zero tests introduce a
limit issue: every interval `[0,r]` with `r>0` admits both Boolean answers,
whereas their intersection admits only true. The Lean module
`QSym.DistributionInspectionWorlds` evaluates a higher-order expression in a
single candidate environment, including repeated reads and draws. For this
example the pair of two error-mass reads is always on the diagonal. Replacing
just the second read by one unfolding makes the two values opposite. A set
of candidate outcomes therefore cannot justify unrestricted substitution
of one unfolding for the recursive term.

### Sequential geometric loops

A loop guarded by a fresh coin with constant continuation probability
`q` in `(0,1)` and total deterministic step `f` has a useful interface.
Starting at `s`, it returns `f^[i] s` with weight `(1-q)·q^i` for every
natural `i`. The states at different times may coincide. In the checked
PSI embedding for this rule the exit returns the final state. An ordinary
sample then passes it to the remainder of the program. This keeps the
recursive approximations finitely supported even when the next statement
starts another unbounded loop.

For example, in `test/qsym/walk-vector.psi` two loops increment separate
counters. Their independent times give the atom `δ(i,j)`. Reading the
second counter alone removes the sum over `i`, since the entire remaining
law is constant in that index. Reading the same counter twice gives
`δ(j,j)` under a single sum. In `test/qsym/walk-captured.psi`, the
increment of the second counter is the first counter's final value.
The times are still independent and the atom becomes `δ(i,j·i)`.

The frontend in `translate/qsymwalks.d` evaluates checked straight-line
assignments over immutable values and identifies writes using declaration
versions. The state solver in `qsym/walk.d` handles constant and affine
differences in the iteration count. Projection commutes with a transition
when the kept successor depends only on the kept state. This permits
omitting the solution of a nonlinear register while keeping its actual
update in the source. A projected-out register used in the answer, a
changing guard, a possible fault or an observation outside this fragment
sends the program back to the other inference rules.

`QSym.GeometricBind` proves the loop law for arbitrary state and
continuation types by comparison on partial probes. The comparison
retains undefined probes. The certificate checks the recurrence and
continuation in `translation`, the printed weights and atom in `answer_eq`,
and their composition in `sourceSound`. The expectation rule contracts
the innermost index first. Earlier times are parameters at that stage.
`QSym.WalkPolynomial` derives the moments of products of powers and
binomial coefficients, so repeated reads are integrated together.
The raw translation and finite-stage diagnostics still show their
ordinary continuation-passing forms.

### Indexed state and independent writes

A deterministic register can be solved before eliminating a row of
writes. The recurrence code in `qsym/register.d` reads a step using a
callback that identifies the previous value. For a natural register,
products add degrees and fixed positive powers multiply them. Thus
`k ·= k` and `k = k^2` both give the value `b^(2^i)` on entry
to visit `i` from seed `b`. A use of the updated value sees visit
`i+1`. With zero visits the result is the seed. Scalar fixed points
and the analysis of loop-carried registers use the same monomial
recognizer and power formula.

For an indexed write the loop analysis checks every recursive branch
against the register step. It substitutes the solution at the program
point of each read. The cell extractor can then build the conditional
product of the individual kernels. A draw before the loop can remain
shared. A back edge whose register depends on a fresh draw, a read of
an earlier cell, or disagreeing steps on different branches prevents
this elimination. The cell type and its observation are handled later.

The scalar proof uses induction on the visit count. The product proof
also reconstructs the state passed to the continuation. For a checked
cell the error behavior travels with the cell kernel. A closed form for
the product can therefore be available even if its mean is unknown.

### Finite comparisons of a fresh continuous draw

A fresh `uniform(a,b)` compared with a cut `c` gives a finite Boolean
kernel. For rational `a < b`, the mass below the cut is
`(min(b,max(a,c))-a)/(b-a)`. Equality has zero mass. The comparison
may face either way. The cut can also be selected by a Boolean in scope,
so a loop state can change the probability on each visit. This conversion
applies at the expression, before building the enclosing fixed point. A
variable holding a sample keeps its shared value across all subsequent
comparisons.

`PSIUniformComparison.lean` derives the probability from the original
operands. It proves equality against partial tests and after arbitrary
checked and unchecked continuations. In particular, a zero probability
does not license dropping a branch with an undefined test. The atomic
loop model now receives a finite representative at this boundary.
The proof concerns the individual draw and its continuation. The former
atomic iteration operator could leave a continuous kernel undefined.

### Endpoint powers and moments

The prelude densities and their normalizers exclude an endpoint where
a negative power would be undefined. Atoms for zero shape are specified
separately. The guard must cover evaluation of the power itself.
Multiplication by zero after evaluating an undefined power is insufficient.

The integration rule reads products of powers of `x` and `1-x` on the unit
interval, or powers of `x` and a decaying exponential of a power on a
positive ray. The guard and the exponents determine applicability.
Constants independent of the integration variable remain outside the
integral. `QSym.GammaIntegral` checks the decomposition and convergence
conditions, and reduces the integral to gamma values. Thus the same
calculation serves normalization and moments. A closed mean does not
imply a closed joint density.

### Inspecting a recursive result

If a callback mixes a successful return of positive weight `a` with
unchanged recursive calls of total weight `w > 0`, a row of total mass
`m` and error mass `e` yields the reading `w·e/(a+w·m)`. Rejection
contributes no mass. A callback may carry unchanged arguments including
functions. Changing a recursive argument requires a different proof.

A leading binding of such a reading can induce a nonmonotone equation.
Iteration from zero can jump over a solution, cycle, or converge to a
strictly larger one. In `test/qsym/inspection-least-threshold.psi` a
failure of weight 1/4 and success of weight 3/4 give the reading 1/8.
A failure of weight 1/4 alone gives 1/5. Both rows reproduce themselves
at threshold 3/20. The second has less mass, so its success measure is
zero even though its error mass is 1/4.

For these pointwise inspections the source operator `inspectAt` gives
priority to a least fixed finite atomic row, ordered by both weight and
visited markers. Its equation must hold for every interpretation at
other arguments. If there is no least row, the source operator retains
the ordinary partial iteration semantics. A certificate using this
fallback proves an increasing chain and verifies that its limit is
minimal among all solutions. This covers `inspection-threshold-mixture`.
The diagnostics for an impossible equation and for incomparable solutions
of a presence test remain distinct. Ordinary recursive functions and
explicit finite stages keep their existing meanings.

The search evaluates one representative of each open interval and
every boundary of the reading in [0,1]. Newly encountered comparisons
refine the partition. Each image is tested at its own exact normalized
reading. The search budget limits compilation, never the number of
unfoldings assumed by a proof. Lean checks the whole image of the source
independently by splitting symbolic comparisons. It checks stability,
order and equivalence on partial probes. The proof uses no assertion
that an enumerated candidate list is exhaustive.

For other supported inspections the existing zero-seeded proof rules
remain available. A presence test sees only whether `e > 0`. Finite
traces can also settle when each next row extends every previous marker
and the final presentation repeats.

### Finite unfoldings

`psi --stages --emit-qsym --error-mass test/qsym/step-recursive.psi`
returns a closed qsym function of a natural depth. Applying it at depths
0, 1, 2 and 3 gives 0, 1, 0 and 1. This gives the recursive inspection an
executable interpretation at each depth, including when no single
subprobability solves the unguarded equation. The ordinary translation
continues to require an admissible fixed point.

At depth zero each residual source fixed point supplies zero output mass.
At depth `n+1` its body has access to the preceding callback. Every use of
that callback in a single unfolding sees the same depth. Sampling twice
uses the ordinary distribution bind each time. Distinct lexical fixed points
each receive the displayed depth. A call through one binder does not spend
a global fuel allowance belonging to a different binder. Exact subexpressions
already compiled by a finite rank keep that interpretation.

For `geometric-while.psi` the success mass through depths zero to three
is 0, 1/2, 3/4 and 7/8. For the alternating inspection the total outcome
mass becomes one after the first unfolding, while the error mass keeps
alternating. Drawing conclusions about the unbounded program from finite
observations requires a limit or fixed-point theorem for the observer.

The guarded-stream theorem in `QSym.DistributionGuardedInspection` gives
a unique sequence to any body whose observation at depth `n` depends
only on its input through that depth. Function application and sampling
preserve this property, even for a continuation that captures the same
recursive approximation. The recursion provides its result one stage later.
If the entire sequence eventually equals a single distribution, that
distribution satisfies the ordinary unfolding equation for a pointwise body.

### Decreasing recursive calls and nested queries

A call can inspect the entire result of a smaller input. A rank may be a
natural argument or the length of an array argument. Subtracting a positive
stride or slicing an array from a positive index decreases that rank whenever
the call is reached. A guard can prove that a variable stride is positive.
Dividing a positive natural argument by a literal greater than one also
decreases it. A failed subtraction or invalid slice raises an error first. The compiler follows calls inside closures and checks
the same proposed ordering at every recursive use. Other arguments may
change, including earlier arguments in the parameter list.

Two such ranks may also decrease lexicographically. For `ranked-lex.psi`,
a call from `(i,j,reset)` can decrement `j` with `i` fixed, or decrement
`i` and reset `j` to the caller's third argument. All earlier outer rows
are available while the inner row is computed. The theorem
`Distribution.Atomic.Lexicographic.exact` proves that the staged result
equals the unique well-founded fixed point, for arbitrary values returned
by the callback. A recursive function escaping this analysis uses the
ordinary kernel rules.

Capitalized `Expectation` and `Marginal` in a loop inspect the paths that
reach the corresponding dynamic visit. Their argument still runs in the
calling path, with its effects. A query in an inner loop can read earlier
inner visits, earlier statements of the same outer visit and the completed
inner loops of earlier outer visits. A query after a sibling loop sees its
complete history. The counters count visits on each path, so two paths
that take different numbers of inner iterations stay distinguishable.

For small, statically bounded `repeat` nests the compiler can enumerate
query visits. A visit is identified by its source site and the iteration
number of each surrounding loop. It gets a shared, delayed computation
of its prefix so an unreachable query need never be evaluated. The query
argument's effects still execute on the calling path. The Lean exporter
reconstructs each prefix from the PSI statements, including earlier visits,
branch conditions and early exits. The budget counts visits across all
sites in the scope. Larger or data-dependent schedules keep the ranked
callback translation.

The translation iterates the recursive body at the type of distributions of
functions. Each stage stores the next callback in a Dirac. Invoking the
callback at stage `n+1` suffices at input `n`. The Lean theorem
`Distribution.Atomic.run_ranked_stages` shows that this equals the
distribution kernel for any body that reads only lower ranks. It preserves
the pointwise distribution, including undefined values.

The scope of qsym's limit model determines which of these recursions
admit a simplification. Export a source certificate with `--lean FILE`
when the program lies in the supported embedding.


To inspect the full geometric law from the actual PSI program, run

```bash
law=$(./psi --emit-qsym --success test/qsym/geometric-while.psi)
printf 'λ(k:ℕ).massD(weightD(λ(x:ℝ).[x=(k:ℝ)],%s))\n' "$law" | qsym/build/qsym
printf 'λ(t:ℝ).massD(weightD(λ(x:ℝ).[x<t],%s))\n' "$law" | qsym/build/qsym
```

The first query gives the mass function on the naturals. The second gives
the strict cumulative probability at every real threshold, including
thresholds at atoms. Its result is `1 - (1/2)^floorN(ceil(t))`.


## Continuous observations

A primitive draw uses its specified density and support. A fresh derived
draw uses `densityAtD` on the success measure. In a checked program,
errors remain a separate contribution. For observations of a transformed
stored draw, PSI can supply qsym with a masked graph of the source
mapping. Solving for a fibre, handling critical points and integrating
scores are qsym operations. Some mappings still give residual integrals
or require additional source-language support.

For instance, `test/add_gauss_uniform.psi` adds an independent uniform
offset to a Gaussian. The expression sent to qsym contains the two draws
and their addition. The terminal observer evaluates the integral of the
Gaussian over the moving interval. The proof of the density uses
`BoundedEq`, with a separate check of the total mass.

### Derivatives of moments

A `sampleFrom` kernel may place a Dirac at the derivative of an
unnormalized first moment, as in `test/qsym/mixture-derivative.psi`.
The checked kernel maps successful outcomes to their values and
errors to zero. PSI sends qsym the function

```text
derivR(λ(t:ℝ). massD(weightD(λ(y:ℝ). y, successes(t))))
```

Here `successes(t)` is the success measure of the callback at `t`.
qsym can differentiate this function repeatedly. At a rational query
it can also compare the left and right polynomial pieces and the
actual value at that point. A jump, an isolated discontinuity or a
corner makes the Dirac undefined. The probability of a PSI runtime
error is then undefined too. If qsym cannot establish either conclusion,
the derivative remains in the result.

### Recursive data

Mutually recursive record declarations whose recursive fields are child records
or arrays of child records use finite paths. A path step identifies a field and
an index within that field. When each record kind has at most one recursive
field, the index alone suffices.

For each record kind, the representation has a partial function from paths to
that kind's ordinary fields and child-array lengths. At the empty path it
returns the root label if the kind matches. At a nonempty path it checks the
field and bounds, then asks the selected child about the remaining path.
Projecting a child takes the original path function and prefixes that child's
step to every query. A missing child has no defined observations. An empty
child array is present and has length zero at its parent.

For finite source values these observations determine the record. The root
label recovers its ordinary fields and the number of children in each array.
Restricting to each child prefix recovers all descendant labels by induction.
The Lean model proves the root, child, missing-step, and injectivity laws for
kind-indexed observations in [RecursiveRecordPaths.lean](../model/RecursiveRecordPaths.lean).
The translation constructs these functions from PSI constructors. For an open
entry with recursive record inputs, the corresponding qsym arguments range
over encodings of source values. Generic recursive families, lexical captures
in a recursive declaration, and recursive occurrences beneath higher-order
fields need additional representation rules.

A read-only method that recurses on a direct child can use the receiver's
height as a recursion bound. Families using that rule store the height at each
node, one plus the maximum of its children's heights, with maximum zero for
an empty child array. While translating the method, each use of its recursive
variable must receive a proper child of the original, unchanged receiver.
A same-receiver call or a method escaping as a callback disables the rule.
Unit-step finite loops traversing children use their range bound as well.

The height and finite-stage theorems in the path model establish that each
eligible call decreases the bound and that the resulting finite iteration
agrees with the fixed point. The PSI regressions include a descent that stops
at each internal node with probability one half.
