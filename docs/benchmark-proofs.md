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
