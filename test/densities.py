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


def evaluators(expression, axis):
    """Evaluate both the actual Python code and its exact rational counterpart."""
    tree = ast.parse(expression.strip(), mode="eval")
    allowed = (ast.Expression, ast.IfExp, ast.BoolOp, ast.And, ast.Compare,
               ast.LtE, ast.Lt, ast.BinOp, ast.Add, ast.Sub, ast.Mult, ast.Div,
               ast.Pow, ast.UnaryOp, ast.USub, ast.Constant, ast.Name, ast.Load)
    for node in ast.walk(tree):
        if (not isinstance(node, allowed)
                or isinstance(node, ast.Name) and node.id != axis
                or isinstance(node, ast.Constant) and type(node.value) is not int):
            raise ValueError(f"Unexpected density syntax: {ast.dump(node)}")

    # Only integer literals, x, arithmetic and interval guards were admitted.
    native = compile(tree, "<psi --python>", "eval")

    # Near the right endpoint the alternating terms can be enormous even
    # when their sum is zero. Scale only the floating-point error allowance
    # by their magnitudes. The rational result must still agree exactly.
    def magnitude(node):
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub)):
            return ast.BinOp(magnitude(node.left), ast.Add(), magnitude(node.right))
        return ast.Call(ast.Name("abs", ast.Load()), [node], [])

    scale = compile(ast.fix_missing_locations(ast.Expression(magnitude(tree.body))), "<scale>", "eval")

    class RationalLiterals(ast.NodeTransformer):
        def visit_Constant(self, node):
            return ast.Call(ast.Name("Q", ast.Load()), [node], [])

    rational = compile(ast.fix_missing_locations(RationalLiterals().visit(tree)), "<exact>", "eval")
    return (lambda x: eval(native, {"__builtins__": {}, axis: float(x)}),
            lambda x: eval(scale, {"__builtins__": {}, axis: float(x), "abs": abs}),
            lambda x: eval(rational, {"__builtins__": {}, axis: x, "Q": Q}))


def quadrature(degree):
    """Integrate on [0,1] exactly through the requested polynomial degree.

    In Newton interpolation the k-th forward difference of the samples
    multiplies binom(degree*t, k). Integrate that basis polynomial and
    distribute its weight back over the samples at t = i / degree.
    """
    weights = [Q(0)] * (degree + 1)
    basis = [Q(1)]
    for k in range(degree + 1):
        area = sum(a / j for j, a in enumerate(basis, 1))
        for i in range(k + 1):
            weights[i] += (-1)**(k-i) * math.comb(k, i) * area
        basis = [(degree*u - k*v) / (k+1) for u, v in zip([0] + basis, basis + [0])]
    return [(Q(i, degree), w) for i, w in enumerate(weights)]


def check(source, lower, step, widths, axis="x"):
    """Check X = lower + step * sum(Uniform(0, w) for w in widths)."""
    result = export(source)
    if result.returncode:
        raise RuntimeError(result.stderr)
    native, scale, exact = evaluators(result.stdout, axis)

    def sample(x, expected):
        actual, approx = exact(x), native(x)
        tolerance = 1e-12 + 1e-11 * scale(x)
        if actual != expected or not math.isclose(approx, float(expected), abs_tol=tolerance, rel_tol=0):
            raise AssertionError(f"{source} at {x}: expected {expected}, got {actual} ({approx})")
        return actual

    # Each convolution after the first raises the degree by one. The
    # second moment adds another two powers. Keep the old seven nodes
    # for low-degree cases and include both endpoints of every cell.
    nodes = quadrature(max(6, len(widths) - 1 + 2))
    moments = [Q(0)] * 3
    for i, poly in enumerate(convolve(widths)):
        for t, weight in nodes:
            x = lower + step * (i + t)
            value = sample(x, sum(a * t**k for k, a in enumerate(poly)) / step)
            for k in range(3):
                moments[k] += step * weight * value * x**k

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
    check(Path("test/qsym/spline-sum.psi"), 0, 1, [1]*11)

    # Integrate the original example in half-unit cells. The continuation
    # contributes one independent half-width draw at the stopping rank.
    check(Path("test/qsym/spline-terminal.psi"), 0, Q(1, 2), [2]*11 + [1], "r")
    check(Path("test/qsym/spline-terminal-affine.psi"), -5, 1, [3]*12 + [4], "r")

    with tempfile.TemporaryDirectory() as directory:
        def loop(name, update, helpers="", *, count=3, start=0, indexed=False):
            path = Path(directory) / (name + ".psi")
            header = f"for _ in 0..{count}" if indexed else f"repeat {count}"
            program = f"def main(){{ x:={start}; {header}{{ x={update}; }} return x; }}"
            path.write_text(f"{helpers}\n{program}\n", encoding="utf-8")
            return path

        helpers = "def step() ⇒ 1-2*uniform(-1,1);\ndef advance(x:ℝ) ⇒ x+step();"
        check(loop("nested", "advance(x)", helpers), -3, 4, [1]*3)
        # The three innovations have coefficients -8, 4, -2 and 1/8, 1/4, 1/2 respectively.
        check(loop("reflected", "1-2*(x+uniform(0,1))"), -7, 2, [4, 2, 1])
        check(loop("fractional", "(x+uniform(0,1))/2-1"), Q(-7, 4), Q(1, 8), [1, 2, 4])

        check(loop("counted", "x+uniform(0,1)", count=11), 0, 1, [1]*11)
        check(loop("range", "x+1-2*uniform(-1,2)", count=12, start=7, indexed=True), -29, 6, [1]*12)
        check(loop("alternating", "uniform(0,1)-x", count=33), -16, 1, [1]*33)

        # The two occurrences of x use the same sample. Thus x+x
        # contributes eleven widths of two, not twenty-two widths of one.
        image = Path(directory) / "shared.psi"
        image.write_text("def main(){ x:=0; for i in 0..11 { x+=uniform(0,1); } "
                         "return x+x+uniform(0,1); }\n", encoding="utf-8")
        check(image, 0, 1, [2]*11+[1], "r")

        # Reflect an entire inner sum, then add a third independent draw.
        tree = Path(directory) / "tree.psi"
        tree.write_text("def main(){ x:=1-2*(uniform(0,1)+uniform(0,1))+uniform(0,1); return x; }\n",
                        encoding="utf-8")
        check(tree, -3, 1, [2, 2, 1])

        # Check the independent-draw path as well as counted loops.
        inline = Path(directory) / "inline.psi"
        inline.write_text("def main(){ x:=0;" + " x+=uniform(0,1);"*33 + " return x; }\n",
                          encoding="utf-8")
        check(inline, 0, 1, [1]*33)

        # The original CAV benchmark asks for 500 draws. Require the
        # compact polynomial and its first moment without expanding it.
        large = loop("large", "x+uniform(0,1)", count=500)

        def raw(source, *flags):
            return subprocess.run([PSI, "--raw", *flags, str(source)], cwd=ROOT,
                                  text=True, capture_output=True, timeout=60, check=True).stdout.strip()

        formula = raw(large)
        assert formula == ("([0≤x∧x≤500]·(∑(k:ℕ). [k<500]·(-1)^k·choose(500,k)"
                           "·max(x-k,0)^499)/499!)·λ[x]"), formula
        assert raw(large, "--expectation") == "250"
        print("large.psi: compact degree-499 density, mean 250")

        # A different final width keeps the group k=n. Dropping that
        # endpoint would give the wrong polynomial on the last half-cell.
        extra = Path(directory) / "extra.psi"
        extra.write_text("def main(){ x:=0; repeat 500 {x+=uniform(0,1);} "
                         "return x+uniform(0,1/2); }\n", encoding="utf-8")
        formula = raw(extra)
        assert formula == ("([0≤r∧r≤1001/2]·(∑(k:ℕ). [k≤500]·(-1)^k·choose(500,k)"
                           "·(max(r-k,0)^500-max(r-k-1/2,0)^500))/(500!·1/2))·λ[r]"), formula
        assert raw(extra, "--expectation") == "1001/4"
        print("extra.psi: compact mixed-width polynomial, mean 1001/4")

        # Unequal widths 1,2,...,2^39 give 2^40 distinct endpoints.
        # The lower endpoint is fixed at zero. The normalizing factor
        # is the product of the widths times the degree factorial.
        doubled = loop("doubled", "2*x+uniform(0,1)", count=40)
        formula = raw(doubled)
        assert formula == ("((∑(b:𝔹^40). (-1)^(∑(i:ℕ). [i<40]·b[i])"
                           "·max(x-(∑(i:ℕ). [i<40]·b[i]·2^i),0)^39)"
                           "/(39!·2^(40·39/2)))·λ[x]"), formula
        assert raw(doubled, "--expectation") == str(Q(2**40-1, 2))
        print("doubled.psi: factored endpoint sum, mean (2^40-1)/2")

        damping = Path(directory) / "damping.psi"
        damping.write_text("def main(n:ℕ){ x:=0; repeat n{ x=x/2+uniform(0,1); } return x; }\n",
                           encoding="utf-8")
        assert raw(damping, "--expectation") == "1-(1/2)^n"
        print("damping.psi: symbolic mean 1-(1/2)^n")

        # The output is a point mass at 7. It has no ordinary real density.
        result = export(loop("constant", "0*(x+uniform(0,1))+7"))
        if result.returncode != 1 or "--python cannot represent" not in result.stderr:
            raise AssertionError(f"Expected a density export refusal: {result.stdout} {result.stderr}")
        print("constant.psi: refused a singular image")


if __name__ == "__main__":
    main()
