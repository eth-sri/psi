#!/usr/bin/env python3
"""Exercise the complete PSI → Lean export, including independently edited endpoints."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PSI = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "psi"


def run(*args, cwd=ROOT, error=False, env=None):
    p = subprocess.run(args, cwd=cwd, text=True, encoding="utf-8",
                       capture_output=True, timeout=240, env=env)
    if (p.returncode != 0) != error:
        raise AssertionError((args, p.returncode, p.stdout[-1800:], p.stderr[-1800:]))
    return (p.stdout + p.stderr if error else p.stdout).strip()


def lean(path, error=False):
    command = ["lean"] if os.environ.get("LEAN_PATH") else ["lake", "env", "lean"]
    return run(*command, path, cwd=ROOT / "qsym/lean", error=error)


def definition(code, name):
    # Edit only the named endpoint. The model and the replay must stay intact.
    match = re.search(rf"^noncomputable def {name}\b.*?(?=\n\S|\Z)", code, re.M | re.S)
    assert match, name
    return match


def export(proof, program, *args):
    output = run(PSI, *args, "--lean", proof, program)
    code = proof.read_text(encoding="utf-8")
    assert output, program
    assert output == run(PSI, *args, program), program
    assert output == run(PSI, "--structural", *args, program), program
    for name in ("source", "answer"):
        body = definition(code, name).group()
        assert "BindingCertificate" not in body, body
    for name in ("translation", "answer_eq", "sourceSound"):
        assert re.search(rf"^theorem {name}\b", code, re.M), name
    assert "#qsym_check_axioms sourceSound" in code
    return output, code


def tamper(path, code, name, pattern, replacement, theorem):
    body = definition(code, name)
    changed, count = re.subn(pattern, replacement, body.group(), count=1)
    assert count == 1 and changed != body.group(), body.group()
    altered = code[:body.start()] + changed + code[body.end():]
    path.write_text(altered, encoding="utf-8")
    diagnostics = lean(path, error=True)
    # A parse failure, missing import or unrelated tactic failure would also
    # return nonzero. Require Lean's first error to be at the intended theorem.
    first = re.search(r":(\d+):\d+: error:", diagnostics)
    assert first, diagnostics[-1200:]
    before = altered.splitlines()[:int(first[1])]
    nearest = next(line for line in reversed(before) if line.startswith("theorem "))
    assert nearest.startswith(f"theorem {theorem} "), (nearest, diagnostics[-1200:])


def check_walk(tmp):
    result, code = export(tmp / "Pair.lean", "test/qsym/walk-vector.psi", "--raw")
    assert result == "∑(i:ℕ). (1/2)^(i+1)·(∑(j:ℕ). (1/2)^(j+1)·δ(i,j)[r₁,r₂])"
    # Check both transitions independently, including the continuation.
    for stage in ("source", "stage1"):
        assert "whileLoop" in definition(code, stage).group()
        tamper(tmp / "WrongStep.lean", code, stage, r"1 : ℕ", "2 : ℕ", "translation")
    tamper(tmp / "WrongWeight.lean", code, "answer", r"1/2 : ℝ", "1/3 : ℝ", "answer_eq")
    tamper(tmp / "WrongSharing.lean", code, "answer", r"cons time1", "cons time0", "answer_eq")

    # The conditional count is tied to both the source transition and
    # the printed binomial law. Its sibling is the complementary count.
    result, code = export(tmp / "Trials.lean", "test/qsym/branch-walk-fresh.psi", "--raw")
    assert "choose(i,j)" in result and "δ(j,(i-j)," in result
    assert "TrialPath.lift" in code and "WalkTrials.printed" in code
    tamper(tmp / "WrongBranch.lean", code, "source", r"st0.1 \+ \(1 : ℕ\)",
           "st0.1 + (2 : ℕ)", "translation")
    tamper(tmp / "WrongTrials.lean", code, "answer", r"ratio 1 3", "ratio 2 3", "answer_eq")
    tamper(tmp / "WrongMiss.lean", code, "answer", r"time0 - hitsst0", "hitsst0", "answer_eq")

    result, code = export(tmp / "Shared.lean", "test/qsym/branch-walk-shared.psi", "--raw")
    assert "choose(" not in result and "WalkChoice.pair" in code
    tamper(tmp / "WrongGate.lean", code, "answer", r"!time0", "time0", "answer_eq")


def check_batch(tmp):
    program = "test/qsym/batch-walk-joint.psi"
    result, code = export(tmp / "Batch.lean", program, "--raw")
    assert "choose(i,j)" in result and "choose(i,k)" in result
    assert "BatchPath.lift" in code
    # A distinct source sample per stream, but a single stopping time.
    tamper(tmp / "WrongRate.lean", code, "source",
           r"rate 2 1\) \(admissible 2 1", "rate 1 2) (admissible 1 2", "translation")
    tamper(tmp / "CopiedBit.lean", code, "source",
           r"bitst0_1\.toNat", "bitst0.toNat", "translation")
    tamper(tmp / "WrongBinomial.lean", code, "answer",
           r"ratio 2 3\)\^hitsst0_1", "ratio 1 3)^hitsst0_1", "answer_eq")
    tamper(tmp / "CopiedCount.lean", code, "answer",
           r"cons hitsst0_1", "cons hitsst0", "answer_eq")


def check_fused(tmp):
    result, code = export(tmp / "Product.lean", "test/qsym/fused-walk-product.psi", "--raw")
    assert result.count("choose(") == 1 and "(1/6)^j" in result
    assert definition(code, "source").group().count("PSI.flip") == 3
    assert "Fuse.Codes.pack" in code
    tamper(tmp / "WrongEvent.lean", code, "source",
           r"bitst0_1\.toNat", "bitst0.toNat", "translation")
    tamper(tmp / "WrongEventRate.lean", code, "answer",
           r"ratio 1 6", "ratio 1 5", "answer_eq")

    # The same printed law can come from a guarded source. Disabling
    # the conditional sampler changes its semantics.
    other, code = export(tmp / "Arm.lean", "test/qsym/fused-walk-arm-direct.psi", "--raw")
    assert result == other and "Mask.lift" in code
    tamper(tmp / "DisabledSampler.lean", code, "source",
           r"if \(decide \(\(bitst0\.toNat\) ≠ 0\)\)", "if false", "translation")


def check_visit(tmp):
    # Replacing the second source bit by the first changes a*b to a.
    # At the other endpoint, conditioning on all visits instead of hits
    # changes the support, even if the probabilities are unchanged.
    result, code = export(tmp / "Joint.lean", "test/qsym/visit-walk-joint.psi", "--raw")
    assert "choose(i,j)" in result and "choose(j,k)" in result
    assert "VisitTree.lift" in code
    tamper(tmp / "DependentBit.lean", code, "source",
           r"bitst0_1\.toNat", "bitst0.toNat", "translation")
    tamper(tmp / "WrongParent.lean", code, "answer",
           r"WalkTrials.printed hitsst0_part0", "WalkTrials.printed time0", "answer_eq")
    tamper(tmp / "WrongPoint.lean", code, "answer",
           r"cons hitsst0_part1", "cons hitsst0_part0", "answer_eq")

    # The two subtrees have conditionally independent draws. Both
    # counts must still refer to the same geometric time.
    result, code = export(tmp / "Groups.lean", "test/qsym/visit-walk-cross.psi",
                          "--raw", "--expectation")
    assert result == "(1/12,1/3,5/6,1/12,19/72)"
    assert "VisitRead.reads" in code and "VisitMoment.Spec.cross" in code
    assert "VisitTree.Codes.cross" in code and "Fuse.Codes.swap" in code
    tamper(tmp / "CoupledGroups.lean", code, "answer",
           r"Nat.choose time0 hitsst0_part2", "Nat.choose hitsst0_part0 hitsst0_part2", "answer_eq")


def check_gate(tmp):
    # Forcing the skipped branch to run changes the mass at zero. Dropping
    # the switch from the readout would make the same error at the other end.
    result, code = export(tmp / "Optional.lean", "test/qsym/gated-walk-one.psi", "--raw")
    assert "δ(i·j)[x]" in result and "WalkGate.lift" in code
    tamper(tmp / "Forced.lean", code, "stage1",
           r"if decide .*? then", "if true then", "translation")
    tamper(tmp / "Unmasked.lean", code, "answer",
           r"\(time0\.toNat\) \* time1", "time1", "answer_eq")


def check_newton(tmp):
    # Reading the incremented register would shift every higher difference.
    result, code = export(tmp / "Trajectory.lean", "test/qsym/newton-walk-old.psi", "--raw")
    assert "choose(i,3)" in result and "WalkNewton.Poly" in code
    tamper(tmp / "Shifted.lean", code, "source",
           r"st0\.1 \+ st0\.2\.1", "st0.1 + (st0.2.1 + 1)", "translation")
    tamper(tmp / "LowerDegree.lean", code, "answer",
           r"Nat.choose time0 3", "Nat.choose time0 2", "answer_eq")

    _, code = export(tmp / "Counted.lean", "test/qsym/newton-walk-count.psi", "--raw")
    tamper(tmp / "Longer.lean", code, "source",
           r"repeatLoop arg0", "repeatLoop (arg0 + 1)", "translation")


def check_binomial(tmp):
    # Thinning hides two counts. Check that the source still repeats on
    # the first draw, and that the readout uses the product probability.
    result, code = export(tmp / "Thinned.lean", "test/qsym/row-walk-thin-down.psi", "--raw")
    assert result.count("choose(") == 1 and "(1/24)^" in result
    tamper(tmp / "WrongCount.lean", code, "source",
           r"repeatLoop arg0", "repeatLoop (arg0 + 1)", "translation")
    tamper(tmp / "IndependentCount.lean", code, "stage1",
           r"repeatLoop st0", "repeatLoop arg0", "translation")
    tamper(tmp / "WrongProduct.lean", code, "answer",
           r"ratio 1 24", "ratio 1 23", "answer_eq")


def check_count_views(tmp):
    # Keep both the checked sampler and its conditional size in the source.
    result, code = export(tmp / "Primitive.lean", "test/qsym/count-view-primitive-thin.psi", "--raw")
    assert result.count("choose(") == 1 and "(1/15)^" in result
    tamper(tmp / "ChangedRate.lean", code, "source",
           r"rate 1 2", "rate 1 3", "translation")
    tamper(tmp / "ChangedSize.lean", code, "stage1",
           r"some \(\(st0 : ℕ", "some ((arg0 : ℕ", "translation")
    tamper(tmp / "ChangedLaw.lean", code, "answer",
           r"ratio 1 15", "ratio 1 16", "answer_eq")
    # The pooled count is sufficient only with the correct mixed term.
    result, code = export(tmp / "Square.lean", "test/qsym/count-view-pool-square.psi", "--raw")
    assert result.count("choose(") == 1
    tamper(tmp / "ChangedSquare.lean", code, "stage2",
           r"2 : ℕ", "3 : ℕ", "translation")


def check_ranges(tmp):
    # These edits distinguish the captured start, the stride and the size.
    _, code = export(tmp / "Strided.lean", "test/qsym/range-walk-variable-divide.psi", "--raw")
    tamper(tmp / "WrongStride.lean", code, "source",
           r"\(arg0 \+ \(1 : ℕ\)\) false true", "(arg0 + (2 : ℕ)) false true", "translation")
    tamper(tmp / "WrongStart.lean", code, "source",
           r"WalkRange.first arg0", "WalkRange.first (arg0 + 1)", "translation")
    _, code = export(tmp / "Remaining.lean", "test/qsym/range-walk-miss-shared-plain.psi", "--raw")
    tamper(tmp / "WrongSize.lean", code, "stage1",
           r"WalkRange.count st0 arg1", "WalkRange.count arg0 arg1", "translation")
    tamper(tmp / "WrongRemainder.lean", code, "answer",
           r"arg1 - hitsst0", "arg1 - 0", "answer_eq")


def check_alignment(tmp):
    # The compact binomial answer still collects to the original three atoms.
    assert run(PSI, "--outcomes", "test/qsym/range-repeat.psi") == (
        "1/4·δ(6:ℝ)+1/2·δ(7:ℝ)+1/4·δ(8:ℝ)")
    _, code = export(tmp / "Descending.lean", "test/qsym/aligned-co-reverse.psi", "--raw")
    assert "WalkReverse.reverse" in code
    # Change the schedule, its use, the visit count and the answer independently.
    tamper(tmp / "Ascending.lean", code, "source",
           r"WalkRange.downAt arg0 arg1", "WalkRange.downAt arg1 arg0", "translation")
    tamper(tmp / "WrongVisit.lean", code, "source",
           r"\+ visitIndex\)", "+ visitIndex + 1)", "translation")
    tamper(tmp / "Boundary.lean", code, "source",
           r"WalkRange.backward arg0 arg1 \(2 : ℕ\) false true",
           "WalkRange.backward arg0 arg1 (2 : ℕ) true true", "translation")
    tamper(tmp / "Remainder.lean", code, "answer",
           r"WalkRange.residue arg0", "WalkRange.residue (arg0 + 1)", "answer_eq")
    # When n = 0 the stride is one, so m visits would overcount.
    _, code = export(tmp / "Clipped.lean", "test/qsym/aligned-co-clip-offset.psi", "--raw")
    tamper(tmp / "NoCorrection.lean", code, "answer",
           r"\(Nat\.sub arg1 \(Nat\.div \(1 : ℕ\) \(arg0 \+ \(1 : ℕ\)\)\)\)", "arg1", "answer_eq")
    # Reversal would produce 10 instead of 14 in the second component.
    ordered = tmp / "ordered.psi"
    ordered.write_text("def main() { [x,y]:=[0,0]; for i in 3..-1..0 { x+=i; y+=x; } return [x,y]; }\n")
    assert run(PSI, "--raw", ordered) in ("δ(6)[r₁]·δ(14)[r₂]", "δ(6,14)[r₁,r₂]")


def check_last_write(tmp):
    # On an empty range the seed survives. On a nonempty range the
    # assignment reads the old value, before the current visit.
    _, code = export(tmp / "Lag.lean", "test/qsym/last-write-previous.psi", "--raw")
    assert "WalkNewton.lastAdvance " in code
    tamper(tmp / "WrongTime.lean", code, "answer",
           r"Nat\.sub arg0 \(1 : ℕ\)", "Nat.sub arg0 (0 : ℕ)", "answer_eq")
    tamper(tmp / "WrongEmpty.lean", code, "answer",
           r"decide \(arg0 = \(0 : ℕ\)\)", "decide (arg0 = (1 : ℕ))", "answer_eq")
    tamper(tmp / "PostUpdate.lean", code, "source",
           r"again \(st0\.2\.1,", "again (st0.2.2,", "translation")


def check_exits(tmp):
    # A hidden weighted sum may be threaded through a second loop,
    # but its final value cannot be replaced by an ordinary count.
    _, code = export(tmp / "Carry.lean", "test/qsym/exit-again-dead.psi", "--raw")
    assert "WalkReverse.orderedWith " in code
    assert "visitIndex * (bitst0.toNat)" in definition(code, "source").group()
    tamper(tmp / "ObserveHidden.lean", code, "stage2",
           r"cons st1\.2\.1 ", "cons st1.2.2.1 ", "translation")
    tamper(tmp / "WrongInitial.lean", code, "stage1",
           r"\(st0\.1,\(st0\.2\.1,", "(st0.1,(st0.2.2.1,", "translation")
    # Both the common continuation and its fresh draws must be gated
    # by the paths that did not already return.
    _, code = export(tmp / "Early.lean", "test/qsym/exit-after.psi", "--raw")
    tamper(tmp / "WrongArm.lean", code, "stage3",
           r"select \(st0\.toNat\) \(0 : ℕ\)", "select (st0.toNat) (2 : ℕ)", "translation")
    tamper(tmp / "WrongGate.lean", code, "stage2",
           r"select \(st0\.toNat\) \(0 : ℕ\) \(1 : ℕ\)",
           "select (st0.toNat) (1 : ℕ) (0 : ℕ)", "translation")


def check_ordered(tmp):
    # An exclusive prefix is a different kernel even though both schedules
    # have the same length, visit the same labels and sum the same x.
    _, code = export(tmp / "Prefix.lean", "test/qsym/ordered-co-prefix.psi", "--raw")
    assert "WalkReverse.ordered " in code
    tamper(tmp / "WrongPrefix.lean", code, "source",
           r"st0\.2\.1 \+ \(st0\.1 \+ visitIndex\)", "st0.2.1 + st0.1", "translation")
    tamper(tmp / "WrongWeight.lean", code, "answer",
           r"Nat\.choose arg0 3", "Nat.choose arg0 2", "answer_eq")
    # The ignored update must still be present in the original loop.
    # A continuation that observes it invalidates the projection proof.
    _, code = export(tmp / "Projection.lean", "test/qsym/ordered-project-weighted.psi", "--raw")
    assert "visitIndex * (bitst0.toNat)" in definition(code, "source").group()
    tamper(tmp / "ExtraRead.lean", code, "stage1",
           r"cons st0\.2\.1 ", "cons st0.2.2.1 ", "translation")
    _, code = export(tmp / "Masked.lean", "test/qsym/ordered-thin.psi", "--raw")
    assert "WalkReverse.branch" in code
    tamper(tmp / "WrongDraw.lean", code, "source",
           r"rate 1 2\) \(admissible 1 2", "rate 1 3) (admissible 1 3", "translation")
    # The earlier count determines the increment. Substituting the
    # thinned count keeps the support bounds but changes the joint law.
    program = "test/qsym/ordered-captured-count.psi"
    output, code = export(tmp / "Captured.lean", program, "--raw")
    tamper(tmp / "WrongCapture.lean", code, "answer",
           r"hitsst1 \* hitsst0_part0", "hitsst1 * hitsst0_part1", "answer_eq")
    check_stream(tmp, program, output, code)
    # Check ordinary inference independently. A live unsupported back
    # edge or a draw propagated through later visits must stay visible.
    live = tmp / "live.psi"
    for body, mean in [
        ("z=2*z+1;", "(6,14,7)"),
        ("z+=i*flip(1/3);", "(6,14,2)"),
        ("z+=flip(1/2); x+=z;", "(9,16,3/2)"),
    ]:
        live.write_text("def main(){ [x,y,z]:=[0,0,0]; for i in 3..-1..0 { x+=i; y+=x; "
                        + body + " } return [x,y,z]; }\n", encoding="utf-8")
        assert run(PSI, "--raw", "--expectation", live) == mean


def check_stream(tmp, program, output, code):
    # The low-memory mode must check and install exactly the same proof.
    path = tmp / "checked result.lean"
    env = dict(os.environ, PSI_LEAN_STREAM="1")
    assert run(PSI, "--raw", "--lean", path, program, env=env) == output
    assert path.read_text(encoding="utf-8") == code
    assert not list(tmp.glob("PsiReplay_*.lean"))
    assert not list(tmp.glob("PsiProof_*.lean"))

    command = ["lean"] if os.environ.get("LEAN_PATH") else ["lake", "env", "lean"]
    command.extend(["-s65536", "-j1", "--run", ROOT / "model/PSIReplay.lean"])
    def reject(source, expected):
        result = run(*command, source, cwd=ROOT / "qsym/lean", error=True)
        assert expected in result, result[-1200:]
    reject(tmp / "WrongCapture.lean", "type mismatch")
    extra = tmp / "ExtraAxiom.lean"
    extra.write_text("import QSym\nnamespace QSym\naxiom stray : False\n"
                     "#qsym_check_axioms stray\nend QSym\n", encoding="utf-8")
    reject(extra, "unexpected axioms")


def check(tmp):
    check_walk(tmp)
    check_batch(tmp)
    check_fused(tmp)
    check_visit(tmp)
    check_gate(tmp)
    check_newton(tmp)
    check_binomial(tmp)
    check_count_views(tmp)
    check_ranges(tmp)
    check_alignment(tmp)
    check_ordered(tmp)
    check_exits(tmp)
    check_last_write(tmp)
    two = tmp / "two.psi"
    two.write_text("def main() ⇒ flip(1/2) + flip(1/2);\n", encoding="utf-8")
    proof = tmp / "Two.lean"
    output, code = export(proof, two)
    law = re.sub(r"\s+|\[[^\]]*\]", "", output.split("=")[-1])
    assert law == "1/4·δ(0)+1/2·δ(1)+1/4·δ(2)", output
    assert definition(code, "source").group().count("flip") == 2
    assert "#qsym_check_axioms reported" in code
    before = two.read_bytes()
    run(PSI, "--lean", two, two, error=True)
    assert two.read_bytes() == before
    lean(proof)
    tamper(tmp / "WrongSource.lean", code, "source", r"1\s*/\s*2", "1 / 3", "translation")
    tamper(tmp / "WrongAnswer.lean", code, "answer", r"nat\s+2\b", "nat 7", "answer_eq")
    tamper(tmp / "WrongWeight.lean", code, "displayed", r"1\s*/\s*4", "1 / 3", "reported")

    # A failed request must preserve a previous export and must never downgrade
    # the requested guarantee to the translation-only --lean-qsym certificate.
    for args in [("--nocheck", two), ("--lean-qsym", proof, two)]:
        message = run(PSI, "--lean", proof, *args, error=True)
        assert "--lean" in message or "Lean export" in message, message
        assert proof.read_text(encoding="utf-8") == code

    # Also fail after generating a valid candidate, during the checker run.
    # Deliberately leave QSym out of Lean's module search path.
    clean = set(tmp.iterdir())
    run(PSI, "--lean", proof, two, error=True, env=dict(os.environ, LEAN_PATH=str(tmp)))
    assert set(tmp.iterdir()) == clean
    assert proof.read_text(encoding="utf-8") == code

    raw, exact = export(tmp / "Exact.lean", two, "--presentation")
    assert raw == run(PSI, "--presentation", two)
    assert "theorem reported " not in exact

    # The presentation is still a function, with no artificial Env argument.
    raw, exact = export(tmp / "Function.lean", "test/parameterized2.psi", "--presentation")
    assert raw == run(PSI, "--presentation", "test/parameterized2.psi")
    assert "→ Program Unit" in definition(exact, "source").group()

    for flags in [(), ("--nonormalize",)]:
        err, report = export(tmp / "NoFailure.lean", "test/expectationTwoFlips.psi", "--raw-error", *flags)
        assert err == "0" and "#qsym_check_axioms reportedError" in report
        assert ("Distribution.FailureMass" if flags else "Distribution.FailureShare") in report

    # Repeated observation of a shared sample contributes evidence only once.
    shared = tmp / "shared.psi"
    shared.write_text("def main() { x := flip(2/3); observe(x); observe(x); return x; }\n",
                      encoding="utf-8")
    _, conditioned = export(tmp / "Shared.lean", shared)
    body = definition(conditioned, "source").group()
    assert body.count("flip") == 1 and body.count("observe") == 2, body
    assert re.search(r"Distribution\.FiniteLaw\.normalized\b[^\n]*\(\.div \(\.nat 2\) \(\.nat 3\)\)", conditioned)

    # Audit whole exports, including any proof terms in the PSI model.
    # A presentation uses the same source translation without a report.
    continuous = tmp / "continuous.psi"
    continuous.write_text("def main() ⇒ uniform(0,1);\n", encoding="utf-8")
    export(tmp / "Continuous.lean", continuous, "--presentation")
    audit = ROOT / "qsym/tools/export_audit.py"
    run(sys.executable, audit, *(tmp / f"{name}.lean"
        for name in ("Two", "Exact", "Function", "Shared", "Continuous")))

    # The mean of an exponential on a Bernoulli draw is obtained from a
    # separate reduction of the projected expression.
    projection = tmp / "projection.psi"
    projection.write_text("def main() ⇒ exp(flip(1/2));\n", encoding="utf-8")
    result, code = export(tmp / "Projection.lean", projection, "--expectation")
    assert result == "𝔼[r] = 1/2·e+1/2", result
    assert "Projection.BindingCertificate.reduction" in code
    assert "#qsym_check_axioms expected" in code
    run(sys.executable, audit, tmp / "Projection.lean")

    # Selecting a method freezes its receiver, including draws shared by
    # the fields. Reading the other field is well typed but changes the law.
    result, code = export(tmp / "Saved.lean", "test/qsym/method-capture.psi")
    assert result == "p[r] = 1/2·δ(1)[r]+1/2·δ(2)[r]", result
    body = definition(code, "source").group()
    assert body.count("flip") == 1 and "closure" in body and "applyClosure" in body, body
    tamper(tmp / "WrongField.lean", code, "source", r"(fieldAt \(some [^)]*\) )1",
           r"\g<1>0", "translation")

    # Joining two type arguments at one carrier changes the tuple layout.
    # A concrete instance can be passed to another function before it runs.
    specialized = tmp / "specialized.psi"
    specialized.write_text(
        "def left[a,b](x:a,y:b):a { return x; }\n"
        "def apply(f:(ℕ×ℕ)→ℕ) { return f(9,11); }\n"
        "def main() { return apply(left[ℕ,ℕ]); }\n", encoding="utf-8")
    result, code = export(tmp / "Specialized.lean", specialized)
    assert result == "p[r] = δ(9)[r]", result
    body = definition(code, "source").group()
    assert "closure" in body and "Fields 2 ℕ" in body, body

    # At i=0 the inner loop is empty. The draw still belongs to the
    # outer visit, including its continuation after the inner loop.
    nested = tmp / "nested.psi"
    nested.write_text(
        "def main() {\n"
        "    for i in 0..2 {\n"
        "        a := flip(1/2);\n"
        "        for j in 0..i { if !a { return true; } }\n"
        "        if !a { return false; }\n"
        "    }\n"
        "    return true;\n"
        "}\n", encoding="utf-8")
    result, code = export(tmp / "NestedRange.lean", nested)
    assert result == "p[r] = 1/2·δ(0)[r]+1/2·δ(1)[r]", result
    body = definition(code, "source").group()
    assert body.count("flip") == 1 and "forCounter" in body, body

    # A signed counter and signed locals share one packed state.
    nested.write_text(
        "def main() {\n"
        "    s := -1;\n"
        "    for i in 0..3 { for j in 0..i { s+=1; } }\n"
        "    return s;\n"
        "}\n", encoding="utf-8")
    result, code = export(tmp / "NestedState.lean", nested)
    assert result == "p[s] = δ(2)[s]", result
    assert "forUntilInts" in definition(code, "source").group()

    # The continuation of a simple range can contain nested loops, and
    # an inner exit can reach another simple range through its parent.
    nested.write_text(
        "def main() {\n"
        "    s := -1;\n"
        "    for i in 0..1 { s += 2; }\n"
        "    for i in 0..2 { for j in 0..i { s += 1; } }\n"
        "    for i in 0..1 { s += 3; }\n"
        "    return s;\n"
        "}\n",
        encoding="utf-8")
    result, code = export(tmp / "MixedRange.lean", nested)
    assert result == "p[s] = δ(5)[s]", result
    assert definition(code, "source").group().count("forStepsInts") == 3
    run(sys.executable, audit, *(tmp / f"{name}.lean"
        for name in ("Specialized", "NestedRange", "NestedState", "MixedRange")))

    # A finite row update and its search continuation can both keep the
    # signed counter in their state. The second loop can leave early.
    search = tmp / "RowSearch.psi"
    search.write_text(
        "def main(){\n"
        "    a := array(2,0:ℤ);\n"
        "    for i in 0..2 { a[i] = uniformInt(0,1); }\n"
        "    for i in 0..2 { if a[i]==0 { return i; } }\n"
        "    return 2;\n"
        "}\n", encoding="utf-8")
    result, code = export(tmp / "RowSearch.lean", search)
    assert result == "p[i] = 1/2·δ(0)[i]+1/4·δ(1)[i]+1/4·δ(2)[i]", result
    body = definition(code, "source").group()
    assert "forSteps " in body and "forStepCounter " in body
    run(sys.executable, audit, tmp / "RowSearch.lean")

    # A fresh continuous observation scores the sampled value once.
    # The evidence is not a unit mass and the displayed law is normalized.
    posterior = tmp / "posterior.psi"
    posterior.write_text("def main(){ x := gauss(1,2); cobserve(gauss(x,1/2),5/2); return x; }\n",
                         encoding="utf-8")
    result, code = export(tmp / "Posterior.lean", posterior, "--expectation")
    assert result == "𝔼[x] = 11/5", result
    assert "cobserveGauss" in definition(code, "source").group()
    assert "Distribution.Normalized source.run displayed" in code
    assert "#qsym_check_axioms expected" in code
    tamper(tmp / "WrongDatum.lean", code, "source", r"literalReal \(5 / 2\)", "literalReal 3", "translation")

    interval = tmp / "UniformInt.psi"
    interval.write_text("def main(){ return uniformInt(1,3); }\n")
    result, code = export(proof, interval, "--expectation")
    assert result == "𝔼[r] = 2" and "uniformInt" in definition(code, "source").group()
    assert "#qsym_check_axioms expected" in code and "#qsym_check_axioms reported" in code

    cases = [
        ("closureCaptureDat", (), ("capture", "consField"), "p[r₁,r₂] = δ(3)[r₁]·δ(3)[r₂]"),
        ("qsym/record-pattern", (), ("fieldAt", "fields 2"), "p[r] = 1/2·δ(32)[r]+1/2·δ(33)[r]"),
        ("monotoneZeroScale", (), ("checkedLog", "uniform"), "p[r] = 0\nPr[error] = 1"),
        ("powerCancel", (), ("powerR", "isIntR", "check"), "p[r] = δ(4)[r]"),
        ("qsym/uniform-floor-zero", (), ("floorR", "nonzeroZ", "check"), "p[r] = 0\nPr[error] = 1"),
        ("sum", (), ("ξ.real 0", "ξ.real 1", "+ᵣ"), "p[r|a,b] = δ(a+b)[r]"),
        ("product", (), ("ξ.real 0", "ξ.real 1", "*ᵣ"), "p[r|a,b] = δ(a·b)[r]"),
        ("typeAnnotation", (), ("hole_y", "hole_z"), "p[x] = δ(y+z)[x]"),
        ("qsym/query-parameter", (), ("call_mean", "flip"), "p[r] = 2/3·δ(1/2)[r]+1/3·δ(3/2)[r]"),
        ("parameterized", (), ("ξ.real 0", "ξ.real 1", "eqR", "observe"),
         "p[arg1',arg2'|arg1,arg2] = [arg1=arg2]·δ(arg1)[arg1']·δ(arg2)[arg2']\nPr[error|arg1,arg2] = [arg1≠arg2]"),
        ("parameterized2", (), ("ξ.real 0", "ξ.real 1", "branch", "observe"),
         "p[|arg1,arg2] = [arg1=arg2]\nPr[error|arg1,arg2] = [arg1≠arg2]"),
        ("parameterized3", (), ("ξ.real 0", "ξ.real 1", "branch", "observe"),
         "p[|arg1,arg2] = 1"),
        ("zeroweightobs", (), ("gauss", "eqR", "observe"), "p[x] = 0\nPr[error] = 1"),
        ("gaussExpectation", (), ("expectationAt", "gauss"), "p[r] = δ(1398/89)[r]"),
        ("gauss_moments2", (), ("expectationAt", "gauss"), "p[r] = δ(1)[r]"),
        ("gauss_moments3", (), ("expectationAt", "gauss"), "p[r] = δ(15)[r]"),
        ("poisson", ("--expectation",), ("poisson",), "𝔼[x] = 2"),
        ("batchArrivals", ("--expectation",), ("poisson", "*ₙ", "+ₙ"), "𝔼[r] = 17"),
        ("degpoisson", ("--expectation",), ("poisson",), "𝔼[r] = 0"),
        ("qsym/union-pair", (), ("packMember", "rowLiteral"), "p[r] = δ(4)[r]"),
        ("qsym/union-bool", (), ("flip", "unpackMember", "rowIndex"), "p[r] = δ(1)[r]"),
        ("closure1", (), ("literalBranch", "foo"), "p[r] = δ(5)[r]"),
        ("closureCapture", (), ("local_", "flip", "«psi_y»"),
         "p[r] = 1/4·δ(2)[r]+1/4·δ(1)[r]+1/2·δ(3)[r]"),
        ("parameterShadowsLocalVariable", (), ("uniform", "foo"), "p[r] = [0≤r∧r≤1]·λ[r]"),
        ("localTypeGeneric", (), ("«psi_T»", "«call_ident»"), "p[r] = δ(2)[r]"),
        ("nestedExpectation", (), ("flip", "«call_bar»"), "p[r] = 2/3·δ(0)[r]+1/3·δ(1)[r]"),
        ("fibonacci", (), ("call_fib",), "p[r] = δ(55)[r]"),
        ("fibonacciChecked", (), ("call_fib",), "p[r] = δ(55)[r]"),
        ("walkObservedRetry", ("--error-mass",), ("call_draw",), "1/13"),
        ("forStep", (), ("forRange", "step := (-1)", "rightOpen := false"), "p[r] = δ(34)[r]"),
        ("forLoop", (), ("forSteps (range 1 10 (_nonzero := of_decide_eq_true rfl))", "psi_j"), "p[i] = δ(45)[i]"),
        ("concat", (), ("fields 3", "rowLength", "check"), "p[|a,b,c] = 1"),
        ("nonintegralWaitingShape", (), ("negBinomialLaw", "expectationLaw"), "p[r] = δ(9/2)[r]"),
        ("risingMean", (), ("negBinomialLaw", "expectationLaw"), "p[r] = δ(14/3)[r]"),
        ("geometricLaw", ("--expectation",), ("geometric",), "𝔼[r] = 1"),
        ("geometricPGF", (), ("geometric", "meanAtChecked"), "p[r] = δ(1/3)[r]"),
        ("geometricThirdMoment", (), ("geometric", "meanAtChecked"), "p[r] = δ(26)[r]"),
        ("geometricRecursion", (), ("recursive", "flip"), "p[r] = ∑(i:ℕ). (1/2)^(i+1)·δ(i)[r]"),
        ("geometricStride", ("--expectation",), ("recursive", "flip"), "𝔼[r] = 8"),
        ("qsym/geometric-while", (), ("whileLoop", "flip"), "p[failures] = ∑(i:ℕ). (1/2)^(i+1)·δ(i)[failures]"),
        ("shortcut", (), ("uniformInt", "nonzeroQ", "branch"), "p[y] = 1/3·δ(1)[y]+1/3·δ(0)[y]\nPr[error] = 1/3"),
        ("qsym/boolean-walk", (), ("call_walk",), "p[r] = 2/3·δ(0)[r]+1/3·δ(1)[r]"),
        ("qsym/defective-tree", (), ("call_tree",), "p[r] = δ(7)[r]"),
        ("walkObservedRetry", ("--success",), ("call_draw",), "6/13·δ(3:ℝ)+2/13·δ(8:ℝ)"),
        ("walkObservedRetry", (), ("call_draw",), "p[r] = 2/3·δ(3)[r]+2/9·δ(8)[r]\nPr[error] = 1/9"),
        ("bertrand", ("--expectation",), ("uniformInt", "observe"), "𝔼[whichBox] = 5/3"),
        ("bernoulli_comp", (), ("leN", "flip"), "p[y,z] = 1/2·δ(1)[y]·δ(1)[z]+1/2·δ(1)[y]·δ(0)[z]"),
        ("whileObservedSteps", (), ("whileTest", "observe"), "p[x] = 1/7·δ(2)[x]\nPr[error] = 6/7"),
        ("whileBiasedWalk", (), ("whileLoop", "flip"), "p[x] = 1/5·δ(0)[x]+4/5·δ(4)[x]"),
        ("whileEarlyReturn", (), ("whileLoop", "flip"), "p[odd] = 2/3·δ(1)[odd]+1/3·δ(0)[odd]"),
        ("whileFairBit", (), ("fields 2", "flip"), "p[left] = 1/2·δ(0)[left]+1/2·δ(1)[left]"),
        ("whileThreePhases", (), ("whileTest", "flip"), "p[phase] = 9/19·δ(0)[phase]+6/19·δ(1)[phase]+4/19·δ(2)[phase]"),
        ("whileCoinGuard", ("--expectation",), ("whileLoop", "flip"), "𝔼[odd] = 2/5"),
        ("whileCoinGuard", ("--success",), ("whileLoop", "flip"), "3/5·δ(false)+2/5·δ(true)"),
        ("whileParity", (), ("whileTest", "flip"), "p[odd] = 3/4·δ(1)[odd]+1/4·δ(0)[odd]"),
        ("whileClosedClass", (), ("whileTest", "flip"), "p[x] = δ(3)[x]"),
        ("whileRetryError", ("--expectation",), ("check", "flip"), "𝔼[r|¬error] = 23/3\nPr[error] = 2/5"),
        ("whileRejectedBranch", (), ("whileTest", "observe"), "p[x] = δ(2)[x]"),
        ("add_uniform2", ("--expectation",), ("uniform 0 1",), "𝔼[w] = 3/2"),
        ("add_gauss_uniform", ("--expectation",), ("gauss 0 1", "uniform 0 1"), "𝔼[z] = 1/2"),
        ("add_gauss", ("--expectation",), ("gauss 1 2", "gauss 2 3"), "𝔼[x₃] = 3"),
        ("repeatedGaussianAlias", (), ("repeatLoop 2", "gauss"), "p[y] = (sqrt(18·π)⁻¹·exp(-1/18·y^2))·λ[y]"),
        ("add_uniform", (), ("uniform 0 1",), "p[z] = max(min(1,z)-max(0,z-1),0)·λ[z]"),
        ("scaleuniform", ("--expectation",), ("uniform",), "𝔼[y] = 1"),
        ("marginalTwoFlips", (), ("normalizedLaw", "flip"), "p[r] = δ(1/4·δ(0)+1/2·δ(1)+1/4·δ(2))[r]"),
        ("expectationTwoFlips", (), ("expectation", "flip"), "p[r] = δ(1)[r]"),
        ("qsym/assert-observe", ("--pmf", "--nonormalize"), ("observe",), "p[r] = 1/4·[r=5]\nPr[error] = 1/2"),
        ("qsym/assert-observe", ("--expectation", "--nonormalize"), ("check",), "𝔼[r] = 5/4\nPr[error] = 1/2"),
        ("whileCoinGuard", ("--expectation", "--nonormalize"), ("flip",), "𝔼[odd] = 2/5"),
        ("qsym/assert-observe", ("--success",), ("check", "observe"), "1/4·δ(5:ℝ)"),
        ("qsym/assert-observe", ("--expectation",), ("check", "observe"), "𝔼[r|¬error] = 5\nPr[error] = 2/3"),
        ("qsym/checked-division", ("--raw-error",), ("check", "divQ"), "1/2"),
        ("assert", (), ("check",), "p[] = 1/3\nPr[error] = 2/3"),
        ("tupleRet", (), ("call_b",), "p[c₁,c₂] = δ(1)[c₁]·δ(2)[c₂]"),
        ("elseif", (), ("branch",), "p[x] = 1/4·δ(3)[x]+1/4·δ(2)[x]+1/2·δ(1)[x]"),
        ("degcauchy", (), ("cauchy", "toReal"), "p[r] = δ(367/50)[r]"),
        ("degchisquared", (), ("chiSquared",), "p[r] = δ(0)[r]"),
        ("deggamma", ("--expectation",), ("gamma",), "𝔼[r] = 0"),
        ("gammaInvalid", (), ("gamma",), "p[r] = 0\nPr[error] = 1"),
        ("degrayleigh", (), ("rayleigh",), "p[r] = δ(0)[r]"),
        ("degstudentT", (), ("studentT",), "p[r] = δ(0)[r]"),
    ]
    for name, flags, expected, view in cases:
        result, code = export(tmp / "Program.lean", f"test/{name}.psi", *flags)
        source = " ".join(definition(code, "source").group().split())
        assert all(part in source for part in expected), (name, source)
        assert result == view, (name, result)
        if name in ("nonintegralWaitingShape", "risingMean"):
            assert "Distribution.Rising.Row.product" in code
        if name in ("nonintegralWaitingShape", "risingMean", "concat", "forLoop",
                    "qsym/record-pattern", "qsym/union-pair", "qsym/union-bool", "closure1", "whileFairBit"):
            run(sys.executable, audit, tmp / "Program.lean")
        assert "#qsym_check_axioms reported" in code, name
        if "--expectation" in flags:
            assert "#qsym_check_axioms expected" in code, name
        if name == "fibonacci":
            assert code.count("Functions.subN.apply") >= 2
            tamper(tmp / "WrongFib.lean", code, "source", r"10 : ℕ", "11 : ℕ", "translation")
        if name == "whileCoinGuard":
            assert "Probe.BindingCertificate.reduction" in code
            if "--expectation" in flags:
                tamper(tmp / "WrongProbe.lean", code, "displayed", r"3/5", "4/5", "reported")
        if name == "geometricRecursion":
            tamper(tmp / "WrongSeries.lean", code, "displayed", r"i\+1", "i+2", "reported")
        if "--nonormalize" in flags:
            assert "Distribution.TotalEq source.run" in code
            if "--expectation" in flags:
                assert "Distribution.RawIntegral " in code
        if name == "add_gauss_uniform":
            assert "#qsym_check_axioms conserved" in code
        if name == "add_gauss":
            assert "#qsym_check_axioms conserved" in code
            tamper(tmp / "WrongMean.lean", code, "average", r" := 3", " := 4", "expected")
        print("PASS", name, *flags, flush=True)

    holes = tmp / "Holes.psi"
    holes.write_text("def readY():ℝ ⇒ ?y;\ndef main() ⇒ ?z+readY();\n")
    result, code = export(proof, holes)
    assert result == "p[r] = δ(y+z)[r]"
    assert "let «call_readY»" in code and "#qsym_check_axioms reported" in code
    tamper(tmp / "WrongAtom.lean", code, "displayed", r"Distribution.diracValue .*",
           "(Distribution.zeroValue : Option (Distribution.D ℝ))", "reported")

    result, code = export(proof, "test/piecewiseAssertion.psi", "--raw-error")
    assert result == "1/2"
    assert "#qsym_check_axioms reportedError" in code

    # Check a scalar integral independently of any density calculation.
    product = tmp / "Product.psi"
    product.write_text("def main(){ x := gauss(0,1); y := uniform(0,1); z := x*y; return z; }\n")
    result, scalar = export(proof, product, "--expectation")
    assert result == "𝔼[z] = 0"
    assert "#qsym_check_axioms expected" in scalar
    assert "#qsym_check_axioms reportedError" in scalar

    # A rejected observation contributes no mass. It cannot justify division.
    impossible = tmp / "Impossible.psi"
    impossible.write_text("def main(){assert(flip(1)); observe(false); return 3;}\n")
    output, empty = export(proof, impossible)
    assert output == "p[r] = 0\nPr[error] = 1" and "Distribution.TotalEq source.run" in empty
    # With zero success mass the projected query proves equality of
    # partial values. It must not claim a defined conditional mean.
    partial = tmp / "Partial.lean"
    assert run(PSI, "--expectation", impossible).endswith("= ⊥")
    result = run(PSI, "--expectation", "--lean", partial, impossible)
    assert result.endswith("= (0·0⁻¹:ℝ)"), result
    code = partial.read_text(encoding="utf-8")
    assert "Projection.BindingCertificate.reduction" in code
    assert "Value.inv (Distribution.massValue success)" in code
    assert "#qsym_check_axioms expected" in code
    run(sys.executable, audit, partial)
    assert proof.read_text(encoding="utf-8") == empty


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
    print("PSI source certificates and endpoint checks passed")
