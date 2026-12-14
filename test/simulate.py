#!/usr/bin/env python3
"""Exercise the native simulator without relying on particular random draws."""

from fractions import Fraction
import math
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PSI = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "psi"


def check_simulation(directory):
    program = directory / "draw.psi"

    def run(body, *options, error=False):
        program.write_text("def main(){ " + body + " }\n", encoding="utf-8")
        result = subprocess.run([PSI, *options, program], text=True, capture_output=True, timeout=30)
        if (result.returncode != 0) != error:
            raise AssertionError((body, options, result.returncode, result.stdout, result.stderr))
        return (result.stderr if error else result.stdout).strip()

    # Rejection conditions the remaining mass. An assertion error remains an outcome.
    posterior = "x := flip(1/3); observe(x); return (x,1/3);"
    assert run(posterior, "--simulate=3").splitlines() == ["(1,1/3)"] * 3
    assert run(posterior, "--simulate=8", "--expectation") == "(1,1/3)"
    assert run("observe(false); return 1;", "--simulate") == "⊥"
    failure = "assert(false); return 2;"
    assert run(failure, "--simulate=2") == "⊥\n⊥"
    assert run(failure, "--simulate=2", "--expectation") == "⊥"
    assert run(failure, "--simulate=2", "--cdf") == "p[r] = 0\nPr[error] = 1"
    assert run(failure, "--simulate=2", "--raw-error") == "1"
    assert run(failure, "--simulate=2", "--cdf", "--raw-error") == "1"
    assert run("return 1/3;", "--simulate=2", "--cdf", "--raw") == "[-r+1/3≤0]"
    assert run("return;", "--simulate") == "()"
    assert "positive" in run("return 1;", "--simulate=0", error=True)

    # A finite empirical mean is exact and is a multiple of one sample's contribution.
    draws = run("return uniformInt(-1,1);", "--simulate=25").splitlines()
    assert len(draws) == 25 and set(draws) <= {"-1", "0", "1"}
    heads = 29 * Fraction(run("return flip(1/3);", "--simulate=29", "--expectation"))
    assert heads.denominator == 1 and 0 <= heads <= 29
    moment = "x := gauss(0,1); return Expectation(x^6);"
    assert run(moment, "--simulate=2") == "15\n15"

    # A checked interval conditioned on a second draw has a finite
    # posterior even if the original sampler contains an unresolved bind.
    draws = subprocess.run([PSI, "--simulate=24", ROOT / "test/bertrand.psi"],
                           text=True, capture_output=True, check=True, timeout=30).stdout.splitlines()
    assert len(draws) == 24 and set(draws) <= {"1", "3"}

    # Wide ranges stay symbolic in qsym. Direct samples remain exact, including
    # the sum used for the mean when it exceeds a machine integer.
    for lo, hi in [(-999, -10), (-512, 511), (1, 256)]:
        body = f"return uniformInt({lo},{hi});"
        draws = run(body, "--simulate=12").splitlines()
        assert len(draws) == 12 and all(lo <= int(x) <= hi for x in draws)
    wide = "x := uniformInt(9007199254740000,9007199254740255); return (x,x+2);"
    means = run(wide, "--simulate=2049", "--expectation")
    x, y = map(Fraction, means.strip("()").split(","))
    assert 9007199254740000 <= x <= 9007199254740255 and y == x + 2
    assert (x * 2049).denominator == 1
    for body in ["return uniformInt(0,9007199254740993);",
                 "return uniformInt(100,255)*9007199254740900;"]:
        assert "precision" in run(body, "--simulate", error=True)

    # Different uses of a local must see the same draw, including in later calls.
    pair = "x := uniform(-1.25,1/4); return (x,gauss(x+1,0));"
    draws = run(pair, "--simulate=8").splitlines()
    assert len(draws) == 8
    for row in draws:
        x, y = map(float, row.strip("()").split(","))
        assert -1.25 <= x <= 0.25 and math.isclose(y, x + 1, abs_tol=1e-14)
    mean = float(run("return uniform(1,2);", "--simulate=16", "--expectation"))
    assert 1 <= mean <= 2


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check_simulation(Path(directory))
    print("PASS native simulation")
