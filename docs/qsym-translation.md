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

The higher-order derivative wrapper in `test/liftSymbolic.psi` differentiates
the first moment of its callback. For a real polynomial callback with integer
coefficients and natural powers, the frontend emits the sum, product, and
power derivative clauses. qsym simplifies their arithmetic in the ordinary
exported certificate. The same clauses apply again to a derivative returned
as a function. Finite Bernoulli choices with constant rational weights may
select different polynomial leaves. Their first moment uses the same
weights, so repeated evaluation of the derivative gives a deterministic
value at each input. `model/DerivativeLimits.lean` proves the clauses and shows
that their values agree with both real limits of the difference quotient.
Input-dependent branch selection requires additional source rules.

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

A terminal observation asks for a measure, a point probability, a CDF or
a moment of the returned value. In particular, a caller that returns
`Marginal(X)` has a distribution as its **value**. The outer Dirac in
`test/marginalTwoFlips.psi` is essential. Sampling that value would be a
different program. Use `--presentation` to inspect the qsym expression
and `--stages` to inspect finite approximations to recursion.

A finite observation may close even if the kernel contains a fixed point.
For example, the two mutually recursive functions in
`test/qsym/mutual-retry.psi` return 0 with weight 1/2, return 1 with
weight 1/4, and restart with weight 1/4. Applying a fresh test function
to the output gives a linear expression in its values at 0 and 1.
Solving for this expression gives weights 2/3 and 1/3. The finite support
observer requires a complete reduction with literal points and exact
coefficients.

A countable distribution can also have a finite description. A shift of
one on every failed toss gives the generating function
`p/(1-(1-p)z)`. Independent waits add, so their generating functions
multiply. Equal poles give Pascal weights. Distinct poles give signed
terms which are added **inside** a single nonnegative weight. For example,
the coefficient at k in `test/geometricStages.psi` is
`(2/3)^(k+1)-(1/2)^(k+1)`. The measure sums those coefficients against
Diracs. The `--pmf` query evaluates the same coefficients only on the
corresponding lattice. A bounded interval retains its original evidence
under `--nonormalize`.

For continuous results an affine branch contributes the source density
times the likelihood, evaluated at the inverse image and divided by the
absolute Jacobian. Constant branches contribute atoms. In higher
dimensions, independent output coordinates can determine the remaining
coordinates. For instance, `test/cobserveSum.psi` has a uniform density
on the interval from 0 to 1/2 for x and a Dirac at 1/2−x for y. Integrating
the two factors gives one. When no output coordinates determine all the
input draws, the affine observer leaves marginalization to the general
solver.

These calculations concern the final result. An observation of a nested
distribution can depend on its domain and its construction. The Lean
output certifies the qsym presentation. The terminal calculations are
checked separately by the PSI tests.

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

### Exact inspection of recursive error probabilities

In a finite tree of flips, returns, assertions and observations, some
recursive inspections have an exact answer. The compiler currently recognizes
functions that return an unchanged parameter or, for real results, a
closed rational expression. Recursive calls must pass the same arguments.
Arguments and results can themselves be functions or distributions. The coin probabilities are interior
rationals. A successful arm inside `infer` guarantees a
positive normalizing mass. The other arm calls the function. Comparisons of
the resulting error probability with zero can test whether the recursive
outcome has any error mass. A local variable can hold that probability.

Let A be the whole outcome law computed when the test reports zero, and B
the law computed when it reports positive. Every fixed point is A or B.
A solves the equation exactly when A has zero error mass. B solves it
exactly when B has positive error mass. The examples exercise all four cases.

| Program | Result |
| --- | --- |
| `inspection-unique.psi` | Both arms have positive error mass. Only B is fixed. It assigns 1/4 to error and 3/4 to returning 7. |
| `inspection-impossible.psi` | A has positive error mass and B has zero error mass. Each answer changes the next observation, so there is no subprobability fixed point. |
| `inspection-incomparable.psi` | Both arms are fixed. A returns 7 with mass 1. B returns 7 with mass 1/2 and fails with mass 1/2. Neither is below the other. |
| `inspection-comparable.psi` | Both arms are fixed. They agree on the successful mass at 7, and B has additional error mass. A is the least solution. |

The comparison uses the mass of each outcome. The theorem
`RecursiveInspection.Cases.least_iff` proves this test for two fixed arms.
For these zero tests, two zero-seeded unfoldings compute the selected
solution. The compiler can produce a smaller term by running the body once
with a callback that witnesses the selected bit. A zero kernel witnesses
zero error and certain failure witnesses positive error. The theorem
`RecursiveInspection.Cases.observed_least` justifies this substitution.
The normal exporter checks the resulting simplifications. Finite unfoldings
remain available for the two diagnostic cases.

When the body compares the normalized error probability to rational
thresholds, each open interval and each threshold is a separate case.
Tests of a nonzero threshold currently share a common anchor probability.
For each possible branch result the compiler computes its exact normalized
error probability and checks the body at that value. It compares the whole
fixed outcomes and emits one call with a callback that witnesses the least
solution. The error-only witness has mass `a*e/(a+w*s)` when `a` is the
successful anchor probability, `w=1-a` and the chosen law has success
mass `s` and error mass `e`.

In `inspection-fixed-boundary.psi`, the unique solution fails with mass
1/2 and returns 7 with mass 1/2. The normalized inspection equals 1/4
at this solution. Zero-seeded unfoldings alternate between certain failure
and certain success. In `inspection-least-threshold.psi`, ordinary
unfoldings settle at the larger of two fixed outcomes. Both have error
mass 1/4. Only the larger one returns 7 with mass 3/4.

A positive observation can also admit a continuity proof before either
branch is evaluated. If crossing a strict lower bound on an atom's mass can
only add outcomes, both arms may depend continuously on the recursive
kernel. The resulting branch is continuous by
`Atomic.PositiveInspection.continuous`. The theorem
`Atomic.PositiveInspection.finite_range` bounds the number of unfoldings
for a monotone body by its number of possible results.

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

The translation iterates the recursive body at the type of distributions of
functions. Each stage stores the next callback in a Dirac. Invoking the
callback at stage `n+1` suffices at input `n`. The Lean theorem
`Distribution.Atomic.run_ranked_stages` shows that this equals the
distribution kernel for any body that reads only lower ranks. It preserves
the pointwise distribution, including undefined values.

The current qsym limit model covers stabilization and suitable increasing
atomic approximations. A positive recursive kernel may still accumulate
continuous outputs beyond the limits supported by that model. For the geometric loop, the probability at every natural
`k` simplifies to `(1/2)·(1/2)^k`, including `k = 0`. In
`test/qsym/mutual-retry.psi`, one round returns zero with probability
1/2, returns one with probability 1/4, or restarts with probability 1/4.
The probabilities of eventually returning zero and one simplify to 2/3 and
1/3. A residual
fixed point is also possible when the simplifier has no closed-form rule.
Type checking, finding a closed form, and proving a PSI-to-qsym adequacy
theorem are separate questions. The Lean certificate exported by `--lean`
proves the qsym simplification of the emitted term.

To inspect the full geometric law from the actual PSI program, run

```bash
law=$(./psi --emit-qsym --success test/qsym/geometric-while.psi)
printf 'λ(k:ℕ).massD(weightD(λ(x:ℝ).[x=(k:ℝ)],%s))\n' "$law" | qsym/build/qsym
printf 'λ(t:ℝ).massD(weightD(λ(x:ℝ).[x<t],%s))\n' "$law" | qsym/build/qsym
```

The first query gives the mass function on the naturals. The second gives
the strict cumulative probability at every real threshold, including
thresholds at atoms. Its result is `1 - (1/2)^floorN(ceil(t))`.


## Affine combinations of continuous draws

For a closed, straight-line PSI entry returning a real value, the translator
can choose a density for the whole result. It tracks an offset and one
coefficient per independent draw. Reading a binding twice uses the same
coefficient. For example, `x+x` has four times the variance of a Gaussian
draw `x`, while adding two independent copies doubles the variance. The
Gaussian case sums the squared coefficients times the source variances.

The uniform case first reflects negative coefficients and shifts the lower
endpoint to `a`. For independent widths `wᵢ` and sum `s`, the density on
`[a,a+s]` is the sum over subsets `S` of

```text
(-1)^|S| max(0, t - a - sum(i in S, wᵢ))^(n-1) / ((n-1)! product(i, wᵢ))
```

for `n ≥ 2`. Integrating against another uniform replaces each truncated
power by the difference of two translated antiderivatives divided by the
new width. The translator combines coincident knots and keeps each term
inside the compact support so qsym can integrate them separately. One
width gives an ordinary uniform and zero coefficients give a point mass.

This calculation requires positive constant widths or variances and
total affine arithmetic on the source coordinates. It accepts shifts
depending on earlier draws. Mixed families, control flow, observations,
unproved preconditions, and expansions exceeding 12 coordinates or 32 knots
use the general translation. Only the outer return takes this path.
As elsewhere, the Lean certificate covers simplification of the chosen
qsym term.

### Products of uniforms

For `X ≥ 0`, a draw from `uniform(0,X)` can use `X U` with a fresh unit
uniform `U`. This also gives the specified point mass when `X = 0`.
Each product tracks its source coordinates. Multiplication of products
requires disjoint coordinates. Squaring a single coordinate uses its own
change of variables.

For a product of `n` independent unit uniforms scaled by `c ≠ 0`, set
`u = t/c`. The negative log of each uniform is exponential with rate one.
Their sum has a gamma density with shape `n`. Transforming back gives
`(-log u)^(n-1) / (|c| (n-1)!)` on `0 < u ≤ 1`. For `c U²`, the density is
`1 / (2 |c| sqrt u)` on that interval instead. Both use zero elsewhere,
so qsym only evaluates the logarithm or inverse square root on its domain.

## Continuous observations

For a fresh real draw with conditional density `[P(s,x)] w(s,x)` given the
prior state `s`, `cobserve(x,t)` returns that likelihood times the continuation
evaluated at `(s,t)`. A source assertion in the sampler still contributes its
error outcome. The compiler recognizes the resolved prelude samplers
`uniform`, `gauss`, `laplace`, and `exponential`. A known positive width,
variance, or scale establishes absolute continuity. Uniform endpoints may also
be affine in one state variable if their difference is a positive constant or
if the observed value provably misses their degenerate atom. A successful
`observe(s!=0)` or checked `assert(s!=0)` certifies that `s^2` is a positive
Gaussian variance. A comparison with zero can also establish a positive
Laplace scale. These facts attach to the value tested, so reassigning the
source variable preserves the distinction between its old and new values.
Total scalar assignments transfer their sign information to the bound result,
including positive rational powers such as `s := (16+x^2)^(1/2)`.
With a constant mean different from a constant observation, a zero-variance
atom contributes zero and a negative variance preserves the prelude error.

When both operands sample, a fresh coordinate on the right can be scored
against the left outcome. The left operand runs first, including its errors
and state updates. For two independent draws from Uniform(0,1) and
Uniform(0,2), the unnormalized evidence is 1/2. A fixed sampler can also
be compared against an independent array lookup. On a bounds error, the
compiler keeps the input sampler and propagates the failure from every
sample, preserving the order of the check. If an independent computation
follows a fresh regular sampler and the program observes the two values
as equal, its output can supply the target. The continuous variable receives
the real coordinate while the other keeps its original type. A failed sampler
precondition takes effect even if the later computation diverges.

A top-level helper may draw one real coordinate, apply total `observe`
filters, and return that coordinate. The caller evaluates the arguments once,
then tests each filter at the observed point. For the sum of Uniform(9,10)
and Uniform(0,1), `observe(x<10)` keeps density 1/2 at 9.5 and zero at 10.

A conditional sampler can choose different continuous laws, or mix one with
a constant atom at a different value from the observation. Its selector runs
in the original state. Each branch returns its likelihood or an error, and
the common continuation runs once. An atom exactly at the observation still
needs singular disintegration.

A fresh real sample from `infer(f)` can also supply the observed coordinate
when the callback exposes a source chart. A callback may filter its draw
with total comparisons before returning it. Its accepted mass normalizes
the pointwise likelihood. For example, conditioning a uniform draw on
`0 ≤ r ≤ 4` by `observe(r < 2)` gives likelihood 1/2 at 1. At 2 the
filter removes the visit, including the obligation to evaluate a partial
continuation there. In checked PSI an empty conditioned law fails the
inference assertion. When the callback itself can fail, `sample` retains
that probability on its error branch. A local variable or alias holding
the inferred distribution keeps the chart and the values captured at
inference time. Assigning a different distribution to the variable replaces
its chart.

A filtered output can be printed directly on its output axis. For example,
`retry-accepted-sample.psi` draws uniformly on [0,1] after any number of
retries and accepts values below 1/2. Its result prints as
`Λ(x:ℝ). if x<1/2 then [0≤x∧x≤1]·λ[x] else 0`. The conditional skips
the continuation at every rejected point. Its pointwise density is
`[0≤x∧x<1/2]`, its mass is 1/2, and its unnormalized first moment is 1/8.

One intervening scalar definition can transform the draw before an observation
or a direct helper call. For a piecewise affine transform, a constant target
away from both one-sided images of the switching point has finitely many
regular inverse points. Each point on its owning branch contributes the
source density times the inverse absolute slope. A constant branch away
from the target contributes zero. Targets at the switching images still
need a separate singularity analysis. A total guard over earlier variables
selects the inverse rule in that state. For example, if `y` is `2*x` or `3*x`
according to a previously drawn fair coin, with `x` uniform on [-1,1],
observing `y=x+1/2` leaves mass 1/4 on the first branch and 1/8 on the second.

For a fractional linear transform with rational coefficients and nonzero
determinant, the compiler can use its unique inverse and inverse Jacobian.
The sampler's pointwise support must exclude the pole; a closed uniform
endpoint counts as part of the support. An observation at the horizontal
asymptote has zero mass. For `x := uniform(1,2); cobserve(1/x,2/3);`, the
result places unnormalized mass 9/4 at 3/2. If the denominator is an
earlier variable, an affine numerator can be inverted separately at each
nonzero denominator. At zero the PSI division raises an error after the
source draw. Observing `y/x=2` for independent Uniform(0,1) draws leaves
unnormalized density `x` on `(0,1/2]`, with mass 1/8.

When the observation maps the fresh draw through a polynomial, a masked graph
fibre supplies its inverse branches and Jacobians. Its mask is the sampler's
support, including closed uniform endpoints. For example, observing `x^2=0`
has an undefined fibre for `uniform(-1,1)` and zero mass for `uniform(1,2)`.
An equality affine in the fresh coordinate with known nonzero derivative can
include other variables from the prior. The affine change of variables puts
the root in the continuation and scales by the inverse absolute derivative.
A sampler may itself appear in an affine expression such as
`center+s*uniform(-1,1)`, where the state supplies the center and a nonzero
slope. The compiler divides the successful likelihood by `abs(s)`. An error
during sampling retains the original precondition failure mass. The center
may also be a function call evaluated before additive noise. Sampling,
checked errors and divergence in this call all precede likelihood scoring.
Read-only methods may use the sign of a closed numeric argument at a direct
call, as in a Kalman observation with a constant time step. A recursive
method checks its fixed-point body for all arguments.

These rules apply to a fresh sampler in either operand and to a draw
immediately followed by its observation. For a positive integer power of an affine map with known nonzero slope,
a provably nonzero target avoids every critical value. The target and
affine intercept may then depend on earlier sampled variables. Other
nonlinear graphs currently require a fixed map and target. A numeric input of
an open, nonrecursive entry is fixed for each invocation. For example,
`main(c) { x:=gauss(0,1); cobserve(x^2,c); return x; }` has an undefined
fibre at zero, no mass at negative inputs, and two atoms of equal weight at
positive inputs. The compiler tracks the bound input values: reassigning `c`
to a sample or passing a sample to a local helper requires joint disintegration. A direct call to a
top-level unary helper can take a sampler directly or immediately follow its
draw when the helper first
observes its real argument at a constant. The compiler conditions the caller's
joint on the evaluated argument and runs the helper's remaining statements.
For example, observing the argument at 1 after drawing it uniformly on [0,2]
passes mass 1/2 into the rest of the helper, including its assertions. Helpers whose suffix inspects the entire program
distribution require a larger inference context. Conditioning through an unknown function value, or after an intervening
stochastic transformation, requires a more general joint disintegration.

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
