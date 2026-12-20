#!/usr/bin/env python3
"""Check external expression formats and exercise plotting with a local stub."""

import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PSI = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "psi"


def run(*args, expression=None, error=False, psi=PSI, env=None):
    command = [psi, *args]
    if expression is not None:
        command.append("--dexpr")
    result = subprocess.run(command, input=expression, env=env, text=True, capture_output=True, timeout=30)
    if (result.returncode != 0) != error:
        raise AssertionError((command, result.returncode, result.stdout, result.stderr))
    return (result.stderr if error else result.stdout).strip()


def check_python(program, name, points, *query):
    source = run("--raw", "--python", *query, program)
    code = compile(source, "<psi>", "eval")
    for value, expected in points:
        actual = eval(code, {"__builtins__": {}, "math": math}, {name: value})
        assert math.isclose(actual, expected), (source, name, value, expected, actual)


def check_formats():
    # Include a fraction in the exponent example. In particular, gnuplot
    # would round 1/2 down to 0, and SymPy needs an exact rational literal.
    for target, tokens in {
        "gnuplot": ("x**2", "1.0/2"),
        "matlab": ("x.^2", "1./2"),
        "mathematica": ("x^2", "1/2"),
        "maple": ("x^2", "1/2"),
        "python": ("x**2", "1/2"),
        "sympy": ("x**2", "sympy.Rational(1,2)"),
        "lisp": ("(expt x 2)", "(/ 1 2)"),
    }.items():
        text = run("--" + target, expression="x^2+1/2\n")
        assert all(token in text for token in tokens), (target, text)

    assert "cannot represent" in run("--python", expression="λ(x:ℝ). x\n", error=True)
    mixed = "Λ(t:ℝ). [0≤t∧t≤1]·λ[t]+δ(1:ℝ)[t]\n"
    assert "mixed measure" in run("--python", expression=mixed, error=True)

    check_python(ROOT / "test/add_uniform.psi", "z", [(-1, 0), (0.25, 0.25), (1, 1), (1.75, 0.25), (3, 0)])
    coin = ROOT / "test/bernoulli_ite.psi"
    check_python(coin, "y", [(0, 0.25), (1, 0.75), (2, 0)])
    check_python(coin, "y", [(-1, 0), (0.5, 0.25), (2, 1)], "--cdf")

    pascal = ROOT / "test/qsym/geom-pascal.psi"
    for target in ("gnuplot", "matlab", "mathematica", "maple", "python", "sympy", "lisp"):
        curve = run("--raw", "--" + target, "--cdf", pascal)
        assert curve and "choose(" not in curve, (target, curve)
    check_python(pascal, "r", [(-1, 0), (0, 1/8), (0.5, 1/8), (1, 5/16), (2, 1/2)], "--cdf")
    # Expanding (r-5)/3 into r/3-5/3 can move a jump to the next bin.
    check_python(ROOT / "test/qsym/geom-phases.psi", "r",
                 [(4.5, 0), (5, 1/12), (7.5, 1/12), (8, 2/9), (11, 163/432)], "--cdf")

    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        higher = tmp / "higher.psi"
        draws = "+".join(["geometric(1/2)"] * 5)
        higher.write_text(f"def main() ⇒ 5+3*({draws});\n", encoding="utf-8")
        points = [(4, 0)]
        mass = 0
        for i in range(12):
            mass += math.comb(i+4, 4) / 2**(i+5)
            points.extend([(5+3*i, mass), (7.5+3*i, mass)])
        check_python(higher, "r", points, "--cdf")
        program = tmp / "mean.psi"
        program.write_text("def main(x:ℝ):ℝ { return x^2+1/2; }\n", encoding="utf-8")
        check_python(program, "x", [(0, 0.5), (2, 4.5)], "--expectation")
        if os.name != "posix":
            return

        # Benchmark files are relative to the executable. Keep all generated
        # files in the sandbox, and make the stub the only program on PATH.
        local = Path(shutil.copy2(PSI, tmp / "psi"))
        (tmp / "library").symlink_to(ROOT / "library", target_is_directory=True)
        env = dict(os.environ, PATH=directory)
        stub = tmp / "gnuplot"
        stub.write_text('#!/bin/sh\nprintf "%s\\n" "$@"\n')
        stub.chmod(0o755)
        plot = tmp / "with 'quotes'.eps"
        output = run("--raw", "--expectation", "--python", "--casbench",
                     "--plot=[-2.5:4]", f"--plot-file={plot}", program, psi=local, env=env)
        assert (tmp / "test/benchmarks/casBench/python/mean.py").read_text().strip() == output
        command = plot.read_text()
        assert "plot [-2.5:4]" in command and "1.0/2" in command and str(plot) not in command
        assert "plot range" in run("--plot=[0:1];exit", program, psi=local, env=env, error=True)


if __name__ == "__main__":
    check_formats()
    print("PASS external formats")
