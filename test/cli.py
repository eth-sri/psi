#!/usr/bin/env python3
"""Exercise end-to-end PSI compatibility flags on the qsym engine."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PSI = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "psi"


def run(*args, error=False):
    p = subprocess.run([PSI, *args], cwd=ROOT, text=True, encoding="utf-8",
                       capture_output=True, timeout=60)
    if (p.returncode != 0) != error or (not error and p.stderr):
        raise AssertionError((args, p.returncode, p.stdout[:250], p.stderr[:250]))
    return (p.stderr if error else p.stdout).strip()


def check():
    mean = "test/expectationTwoFlips.psi"
    marginal = "test/marginalTwoFlips.psi"
    posterior = "test/bertrand.psi"
    mixed = "test/qsym/assert-observe.psi"
    bounds = "test/negativeBoundsCheck.psi"
    assert run("--raw", mean) == "δ(1)[r]"
    assert run("--raw", marginal) == "δ(1/4·δ(0)+1/2·δ(1)+1/4·δ(2))[r]"
    assert run("--expectation", mean) == "𝔼[r] = 1"
    assert run("--cdf", mean) == "p[r] = [1≤r]"
    assert run("--raw", "--expectation", "test/bernoulli_comp.psi") == "(1,1/2)"
    assert run("--expectation", "test/assertExp.psi") == "𝔼[x|¬error] = 2\nPr[error] = 1/2"
    assert run("--pdf", posterior) == "p[whichBox] = 2/3·δ(1)[whichBox]+1/3·δ(3)[whichBox]"
    assert run("--raw", "--expectation", "--nonormalize", posterior) == "5/6"
    assert run("--raw-error", mixed) == "2/3"
    assert run("--raw-error", "--nonormalize", mixed) == "1/2"
    assert run("--raw-error", bounds) == "1"
    assert run("--raw-error", "--noboundscheck", bounds) == "0"
    assert run("--raw-error", "--noboundscheck", mixed) == "2/3"
    assert run("--raw", "--expectation", "test/zeroweightobs.psi") == "⊥"
    assert run("--expectation", "test/typeAnnotation.psi") == "𝔼[x] = y+z"
    assert run("--kill", mean) == run(mean)
    assert "statement: " in run("--trace", posterior)
    assert "uniformInt(" in run("--distributions")
    assert run("--raw", "--expectation", "--integratedeltas", posterior) == "5/3"
    assert "∫" in run("--raw", "--expectation", "--nointegrate", posterior)
    assert "∫" in run("--raw", "--expectation", "--integratedeltas", "test/add_gauss.psi")
    assert "choose one" in run("--raw", "--raw-error", mean, error=True)
    assert "real numbers" in run("--expectation", marginal, error=True)
    assert "unknown option" in run("--dp", mean, error=True)
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp) / "Marginal.lean"
        assert run("--lean", proof, marginal) == run(marginal)
        assert proof.stat().st_size and "theorem" in proof.read_text(encoding="utf-8")
        assert run("--presentation", marginal) != run(marginal)
        case = Path(tmp) / "coin.psi"
        case.write_text("def main(){ x:=flip(1/2); return Marginal(x+x); }", encoding="utf-8")
        assert run(case) == "δ(1/2·δ(0)+1/2·δ(2))"
        case.write_text("def main() ⇒ sample(Marginal(flip(1/2)+flip(1/2)));", encoding="utf-8")
        assert run("--success", case) == "1/4·δ(0)+1/2·δ(1)+1/4·δ(2)"


if __name__ == "__main__":
    check()
    print("PASS native PSI queries and CLI")
