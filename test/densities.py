#!/usr/bin/env python3
"""Check PSI's Python exports from the PSI repository root, using only Python 3.

The reference repeatedly integrates local polynomials over a sliding window.
It uses no qsym knots, coefficients, result annotations, or spline formulas.
"""

import ast
import math
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from itertools import zip_longest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
PSI = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "psi"


def convolve(widths):
    """Density of a sum of independent Uniform(0, w), w in integer grid units.

    Each cell stores coefficients in ascending powers of the local coordinate
    t in [0, 1]. The next PDF at z is (CDF(z) - CDF(z - w)) / w.
    """
    cells = [[Q(1, widths[0])] for _ in range(widths[0])]
    for width in widths[1:]:
        cumulative = []
        mass = Q(0)
        for poly in cells:
            integral = [mass] + [a / k for k, a in enumerate(poly, 1)]
            cumulative.append(integral)
            mass = sum(integral)
        assert mass == 1

        def cdf(i):
            if i < 0:
                return [Q(0)]
            if i >= len(cumulative):
                return [Q(1)]
            return cumulative[i]

        cells = [
            [(a - b) / width for a, b in zip_longest(cdf(i), cdf(i - width), fillvalue=Q(0))]
            for i in range(len(cells) + width)
        ]
    return cells


def export(source):
    return subprocess.run(
        [PSI, "--raw", "--python", str(source)], cwd=ROOT,
        text=True, capture_output=True, timeout=60,
    )


def evaluators(expression):
    """Evaluate both the actual Python code and its exact rational counterpart."""
    tree = ast.parse(expression.strip(), mode="eval")
    allowed = (ast.Expression, ast.IfExp, ast.BoolOp, ast.And, ast.Compare,
               ast.LtE, ast.Lt, ast.BinOp, ast.Add, ast.Sub, ast.Mult, ast.Div,
               ast.Pow, ast.UnaryOp, ast.USub, ast.Constant, ast.Name, ast.Load)
    for node in ast.walk(tree):
        if (not isinstance(node, allowed)
                or isinstance(node, ast.Name) and node.id != "x"
                or isinstance(node, ast.Constant) and type(node.value) is not int):
            raise ValueError(f"Unexpected density syntax: {ast.dump(node)}")

    # Only integer literals, x, arithmetic and interval guards were admitted.
    native = compile(tree, "<psi --python>", "eval")

    class RationalLiterals(ast.NodeTransformer):
        def visit_Constant(self, node):
            return ast.Call(ast.Name("Q", ast.Load()), [node], [])

    rational = compile(ast.fix_missing_locations(RationalLiterals().visit(tree)), "<exact>", "eval")
    return (lambda x: eval(native, {"__builtins__": {}, "x": float(x)}),
            lambda x: eval(rational, {"__builtins__": {}, "x": x, "Q": Q}))


def check(source, lower, step, widths):
    """Check X = lower + step * sum(Uniform(0, w) for w in widths)."""
    result = export(source)
    if result.returncode:
        raise RuntimeError(result.stderr)
    native, exact = evaluators(result.stdout)

    def sample(x, expected):
        actual = exact(x)
        if actual != expected or not math.isclose(native(x), float(expected), rel_tol=1e-11, abs_tol=1e-12):
            raise AssertionError(f"{source} at {x}: expected {expected}, got {actual} ({native(x)})")
        return actual

    # Seven-point closed Newton-Cotes is exact through degree seven. Our
    # highest density degree is four. The second moment adds two powers.
    weights = (41, 216, 27, 272, 27, 216, 41)
    assert len(widths) - 1 + 2 <= 7
    moments = [Q(0)] * 3
    for i, poly in enumerate(convolve(widths)):
        for j, weight in enumerate(weights):
            t = Q(j, 6)
            x = lower + step * (i + t)
            value = sample(x, sum(a * t**k for k, a in enumerate(poly)) / step)
            for k in range(3):
                moments[k] += step * Q(weight, 840) * value * x**k

    for offset in (Q(1, 1000), 1, 10):
        sample(lower - step * offset, 0)
        sample(lower + step * (sum(widths) + offset), 0)
    mean = lower + step * Q(sum(widths), 2)
    variance = step**2 * Q(sum(w*w for w in widths), 12)
    if moments != [1, mean, mean**2 + variance]:
        raise AssertionError(f"{source}: incorrect moments {moments}")
    print(f"{source.name}: mass {moments[0]}, mean {moments[1]}, second moment {moments[2]}")


def main():
    check(Path("test/colorado/cav-example-1.psi"), 0, 1, [1]*5)
    check(Path("test/qsym/affine-uniform-loop.psi"), -6, 2, [1]*3)

    with tempfile.TemporaryDirectory() as directory:
        def loop(name, update, helpers=""):
            path = Path(directory) / (name + ".psi")
            path.write_text(helpers + "\ndef main(){ x:=0; repeat 3{ x=" + update + "; } return x; }\n",
                            encoding="utf-8")
            return path

        helpers = "def step() ⇒ 1-2*uniform(-1,1);\ndef advance(x:ℝ) ⇒ x+step();"
        check(loop("nested", "advance(x)", helpers), -3, 4, [1]*3)
        # The three innovations have coefficients -8, 4, -2 and 1/8, 1/4, 1/2 respectively.
        check(loop("reflected", "1-2*(x+uniform(0,1))"), -7, 2, [4, 2, 1])
        check(loop("fractional", "(x+uniform(0,1))/2-1"), Q(-7, 4), Q(1, 8), [1, 2, 4])

        # The output is a point mass at 7. It has no ordinary real density.
        result = export(loop("constant", "0*(x+uniform(0,1))+7"))
        if result.returncode != 1 or "--python cannot represent" not in result.stderr:
            raise AssertionError(f"Expected a density export refusal: {result.stdout} {result.stderr}")
        print("constant.psi: refused a singular image")


if __name__ == "__main__":
    main()
