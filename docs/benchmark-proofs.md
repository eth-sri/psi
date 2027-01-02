# Per-benchmark PSI source certificates

Build the Lean library once as described in [Checking PSI source and qsym
results](qsym-lean.md). From the PSI root, run a small set covering a
distribution-valued result, a mean and an unbounded loop.

```sh
(cd qsym/lean && lake build QSym)
make test-benchmark-proofs \
  BENCHMARKS='test/expectationTwoFlips.psi test/marginalTwoFlips.psi test/whileCoinGuard.psi'
```

The three programs have four result annotations. A successful run produces
four separate Lean files. For example, the first program returns a point mass
at one and has a second query for its mean. Inspect these files independently.

```sh
cd qsym/lean
lake env lean -s65536 ../../build/proofs/test/expectationTwoFlips.psi/expected.lean
lake env lean -s65536 ../../build/proofs/test/expectationTwoFlips.psi/qsym-expectation.lean
```

## Checking a large individual proof

If Lean runs out of memory keeping command snapshots for a long reduction
trace, select sequential checking for that invocation.

```sh
PSI_LEAN_STREAM=1 ./psi --raw --lean /tmp/answer.lean test/qsym/ordered-captured-count.psi
```

This selects a Lean frontend driver embedded in PSI. It uses the same
library and proof text, checks each command synchronously and processes
diagnostics before releasing command metadata. The environment, parser
state and scopes carry over to the next command. The driver does not
change the axioms allowed by QSym. As with the ordinary checker, an error
leaves the requested output file untouched. Allow extra time for large
traces, especially if a test harness sets a timeout.

To replay the exported file this way independently, run

```sh
cd qsym/lean
lake env lean -s65536 -j1 --run ../../model/PSIReplay.lean /tmp/answer.lean
```

## Checking a larger suite

Omitting `BENCHMARKS` selects the full suite. This is a coverage check and
will fail on unsupported source constructs or queries. Choose `--jobs` with
care, since each worker may run a separate Lean process. On POSIX the
timeout applies to the compiler's process group, including Lake and Lean.

```sh
make test-benchmark-proofs PROOF_DIR=build/proofs PROOF_FLAGS='--jobs=2 --bad'
```

For one certificate per primary distribution, pass `--lean-primary` alongside
`--lean=DIR`. The other queries still run and must match their annotations.
The summary counts only the requested certificates. For example, the three
programs above give four checks and three certificates in this mode.

```sh
./test/runtests --lean=build/primary --lean-primary --timeout=240 --jobs=2 \
  test/expectationTwoFlips.psi test/marginalTwoFlips.psi test/whileCoinGuard.psi
```

## What a pass means

For each requested certificate the runner checks the usual PSI result first.
It runs the same query again with `--lean FILE`, using the same arguments
and the same exact output and residual checks. PSI invokes Lean before
exporting. The runner requires a fresh PSI source proof with `sourceSound`
and a claim for the result being tested. For example, the distribution needs
`reported` and the expectation needs `expected`. A qsym reduction by itself
cannot satisfy the check. See [the proof guide](qsym-lean.md) for the
mathematical relations and the limits of what the kernel verifies.

Inside the output directory, each source keeps its project-relative path,
including the `.psi` suffix. Each query gets a file named after its annotation
with spaces replaced by hyphens. External sources go under `external/` with
a hash of the full path to distinguish equal file names. Only successful
checks replace an existing file. A failed rerun reports a regression and
leaves any previous certificate intact. Use a fresh directory if you need
exactly the certificates from one run.

Compilation-error tests still check source diagnostics. Skipped programs
and missing expectations produce no certificates. Pending programs can
still have active projection checks. A proof run with no eligible result
annotations exits unsuccessfully.

## Recursive kernels at concrete arguments

Use the same natural-number recurrence with ordinary subtraction and with
checked `sub`. The checked version can return a failure marker at every call.
A third program reaches a subtraction outside its domain.

```sh
./test/runtests --lean=build/recursion --timeout=600 --jobs=2 \
  test/fibonacci*.psi test/coordinationGameRecursive.psi
./psi --emit-qsym test/fibonacciCheckedLarge.psi
```

Both large examples return the point mass at the same 209-digit integer.
In the certificate, compare the recursive body in `source` with the PSI
program. The simplified `answer` carries one extra Dirac constructor in
the checked case. The outer distribution records the program's choice of
a success or failure marker. The displayed law has only one Dirac.

The simplifier specializes the recursive kernel at the supplied argument
and asks the scalar solver to evaluate its deterministic recurrence.
`Recursion.function_dirac_at` transfers a defined value to an ordinary
kernel. For the marked kernel, `Recursion.function_checked_at` uses a
one-way simulation. Whenever an unfolding returns a value, the checked
unfolding must return that same value as a success. This leaves inputs
where the scalar computation is undefined unconstrained. In particular,
`test/fibonacciUnderflow.psi` has zero successful mass and error mass one.

The mutual recursion example instead uses agreement between successive
coin flips. All 17 outcomes must agree, so the unnormalized masses are
`(2/5)^17` and `(3/5)^17`. Check the scope of the call back to `bob` in the
local definition of `alice` and compare the result with `reported`.
