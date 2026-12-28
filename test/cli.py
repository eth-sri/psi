#!/usr/bin/env python3
"""Exercise end-to-end PSI compatibility flags on the qsym engine."""
import math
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


def check_gaussian_convolution(source, lower, upper, sigma, density):
    """Compare the symbolic density and CDF with independent quadrature."""
    pdf = run("--raw", source)
    cdf = run("--raw", "--cdf", source)
    assert "λ[r]" in pdf and "erf(" in pdf and "∫" not in pdf
    assert "erf(" in cdf and "exp(" in cdf and "∫" not in cdf
    # The densities change polynomial at integers. Each piece gets an
    # even number of subintervals for Simpson's rule.
    n = 512 * (upper - lower)
    step = (upper - lower) / n
    for flags, kernel in (
            ((), lambda t: math.exp(-t*t/2) / (math.sqrt(2*math.pi)*sigma)),
            (("--cdf",), lambda t: math.erfc(-t / math.sqrt(2)) / 2)):
        formula = compile(run("--raw", "--python", *flags, source), source, "eval")
        for r in (-3, -0.5, 0, 1.5, 3, 6):
            def integrand(i):
                x = lower + i * step
                return density(x) * kernel((r - x) / sigma)
            interior = math.fsum((4 if i % 2 else 2) * integrand(i) for i in range(1, n))
            expected = step * (integrand(0) + interior + integrand(n)) / 3
            actual = eval(formula, {"__builtins__": {}, "math": math, "r": r})
            assert abs(expected - actual) < 1e-11, (source, flags, r, expected, actual)


def check_coordinates():
    """Keep the coordinate type on both sides of an unresolved result."""
    posterior = "test/bertrand.psi"
    # Checked kernels range over success/error markers. Products and unit
    # can also lack a single axis.
    for path in (posterior, "test/tupleRet.psi"):
        law = run("--nointegrate", "--presentation", path)
        assert run("--nointegrate", path) == "unnormalized outcomes = " + law
    assert run("--nointegrate", "test/parameterized2.psi").startswith(
        "unnormalized outcomes(arg1,arg2) = Λ(")
    # Preserve a named axis even when the kernel retains an integral.
    cav = "test/colorado/cav-example-1.psi"
    density = run("--raw", cav)
    assert run(cav) == "p[x] = " + density and density.endswith("·λ[x]")
    residual = run("--nointegrate", cav)
    assert residual.startswith("unnormalized outcomes[x] = (∫(") and ")[x]" in residual
    assert run("--nointegrate", "--pdf", cav) == residual
    with tempfile.TemporaryDirectory() as tmp:
        case = Path(tmp) / "coordinate.psi"
        case.write_text("def main(x:ℝ){pv5:=sin(x+uniform(0,1));return pv5;}", encoding="utf-8")
        label, body = run(case).split(" = ", 1)
        assert label == "unnormalized outcomes[pv5|x]"
        assert "[pv5]" in body and "∫(pv5:" not in body and "δ(x+" in body


def check():
    mean = "test/expectationTwoFlips.psi"
    marginal = "test/marginalTwoFlips.psi"
    posterior = "test/bertrand.psi"
    mixed = "test/qsym/assert-observe.psi"
    bounds = "test/negativeBoundsCheck.psi"
    assert run(mean) == "p[r] = δ(1)[r]"
    assert run(marginal) == "p[r] = δ(1/4·δ(0)+1/2·δ(1)+1/4·δ(2))[r]"
    assert run("--outcomes", marginal) == "δ(1/4·δ(0)+1/2·δ(1)+1/4·δ(2))"
    assert run("test/typeAnnotation.psi") == "p[x] = δ(y+z)[x]"
    assert run("test/tupleRet.psi") == "p[c₁,c₂] = δ(1)[c₁]·δ(2)[c₂]"
    assert run("test/parameterized2.psi") == (
        "p[|arg1,arg2] = [arg1=arg2]\nPr[error|arg1,arg2] = [arg1≠arg2]")
    assert run("test/qsym/boolean-walk.psi") == "p[r] = 2/3·δ(0)[r]+1/3·δ(1)[r]"
    assert run("test/qsym/defective-tree.psi") == "p[r] = δ(7)[r]"
    for path in ("test/parameterized.psi", "test/parameterized2.psi",
                 "test/qsym/boolean-walk.psi", "test/qsym/defective-tree.psi"):
        answer = run(path)
        assert run("--pdf", path) == answer
        raw = run("--raw", path)
        if path == "test/parameterized.psi":
            assert answer == ("p[arg1',arg2'|arg1,arg2] = if arg1=arg2 then δ(arg1,arg2)[arg1',arg2'] else 0"
                              "\nPr[error|arg1,arg2] = [arg1≠arg2]")
            assert raw == "[arg1=arg2]·δ(arg1,arg2)[arg1',arg2']"
        else:
            assert raw == answer.splitlines()[0].split(" = ", 1)[1]
    assert run("test/zeroweightobs.psi") == "p[x] = 0\nPr[error] = 1"
    density = run("test/add_gauss.psi")
    assert density.startswith("p[x₃] = ") and density.endswith("·λ[x₃]")
    assert run("--pmf", "test/geometric5.psi") == (
        "p[r] = 389/768·[r=0]+241/768·[r=1]\nPr[error] = 23/128")
    assert run("--raw", "--expectation", "test/geometric5.psi") == "241/630"
    # Densities of U(-1,2) - 2 U(0,1) and of three independent U(0,1)'s.
    check_gaussian_convolution("test/noisyBox.psi", -3, 2, math.sqrt(2),
                               lambda x: (min(2, x + 2) - max(-1, x)) / 6)
    # The first draw enters both the conditional mean and the returned
    # expression. Its total coefficient is four.
    check_gaussian_convolution("test/qsym/affine-gaussian-noise.psi", -7, 11, 2,
                               lambda x: (min(12, x + 3) - max(-4, x + 1)) / 32)
    check_gaussian_convolution("test/sve_sub.psi", 0, 3, 1,
                               lambda x: (x*x - 3*max(x-1, 0)**2 + 3*max(x-2, 0)**2) / 2)
    # A ratio such as 8*(1/3)-5/3 need not be exactly 1 in floating point.
    # Membership must reject points on either side without a tolerance.
    batch = compile(run("--raw", "--python", "test/batchArrivals.psi"), "batchArrivals", "eval")
    for i in range(9):
        x = 5 + 3*i
        expected = math.exp(-4) * 4**i / math.factorial(i)
        for r in (x, x-1, x+0.5, math.nextafter(x, math.inf), math.nextafter(x, -math.inf)):
            actual = eval(batch, {"__builtins__": {}, "math": math, "r": r})
            assert abs(actual - (expected if r == x else 0)) < 1e-12, (r, actual)
    assert run("--pmf", "test/degpoisson.psi") == "p[r] = [r=0]"
    assert run("--pmf", "test/poisson.psi") == "p[x] = [x∈ℕ]·exp(-2)·2^x/x!"
    assert run("--pmf", "test/combinedCounts.psi") == "p[r] = [r∈ℕ]·exp(-4)·4^r/r!"
    assert run("--pmf", "test/waitingForTwo.psi") == "p[r] = [r∈ℕ]·1/4·(r+1)·(1/2)^r"
    for name, value in (("combinedCounts", "4"), ("batchArrivals", "17"),
                        ("waitingForTwo", "2"), ("waitingForThree", "3")):
        assert run("--raw", "--expectation", f"test/{name}.psi") == value
    assert run("--raw", "--expectation", "test/coin_bias.psi") == "3/5"
    assert run("--raw", "--expectation", "test/coin_bias_small_nice.psi") == "4/7"
    assert run("--raw", "--expectation", "test/posteriorOdds.psi") == "3/7"
    assert run("--pmf", "--raw", "--nonormalize", "test/betaForecast.psi") == (
        "1/5·[first=1]·[next₁=1]·[next₂=1]+1/5·[first=1]·[next₁=0]·[next₂=0]")
    assert run("--raw-error", "test/conflictingEvidence.psi") == "1"
    assert run("--raw", "--nonormalize", "test/coin_bias_small.psi") == (
        "([0≤p∧p≤1]·(-p+1)·p^4)·λ[p]")
    assert run("--pmf", mean) == "p[r] = [r=1]"
    assert run("--pmf", marginal) == "p[r] = [r=1/4·δ(0)+1/2·δ(1)+1/4·δ(2)]"
    assert run("--pmf", "--raw", "test/tupleRet.psi") == "[c₁=1]·[c₂=2]"
    assert run("--pmf", posterior) == "p[whichBox] = 2/3·[whichBox=1]+1/3·[whichBox=3]"
    assert run("--pmf", "--nonormalize", posterior) == "p[whichBox] = 1/3·[whichBox=1]+1/6·[whichBox=3]"
    assert run("--pmf", mixed) == "p[r] = 1/3·[r=5]\nPr[error] = 2/3"
    assert run("--pmf", "--raw", "test/geometricStride.psi") == "[(r-4)/2∈ℕ]·1/3·(2/3)^((r-4)/2)"
    assert run("--pmf", "--raw", "test/geometric.psi") == "[x∈ℕ∧x<11]·59049/175099·(2/3)^x"
    assert "discrete distribution" in run("--pmf", "test/add_gauss.psi", error=True)
    for switch in ("--pdf", "--cdf", "--expectation", "--raw-error", "--simulate", "--python"):
        assert "--pmf" in run("--pmf", switch, mean, error=True)
    assert run("--raw", mean) == "δ(1)[r]"
    assert run("--raw", marginal) == "δ(1/4·δ(0)+1/2·δ(1)+1/4·δ(2))[r]"
    assert run("--expectation", mean) == "𝔼[r] = 1"
    assert run("--cdf", mean) == "p[r] = [1≤r]"
    assert run("--raw", "--expectation", "test/bernoulli_comp.psi") == "(1,1/2)"
    assert run("--expectation", "test/assertExp.psi") == "𝔼[x|¬error] = 2\nPr[error] = 1/2"
    assert run("--pdf", posterior) == "p[whichBox] = 2/3·δ(1)[whichBox]+1/3·δ(3)[whichBox]"
    assert run(posterior) == run("--pdf", posterior)
    assert run("--nonormalize", posterior) == "p[whichBox] = 1/3·δ(1)[whichBox]+1/6·δ(3)[whichBox]"
    assert run(mixed) == "p[r] = 1/3·δ(5)[r]\nPr[error] = 2/3"
    assert run("--outcomes", mixed) == "1/4·δ(δ(5:ℝ))+1/2·δ(Λ(x:ℝ). 0)"
    check_coordinates()
    assert run("--raw", "--expectation", "--nonormalize", posterior) == "5/6"
    assert run("--raw", "--nonormalize", "test/constraints.psi") == (
        "(1/2·erf(3·sqrt(2)⁻¹)-1/2·erf(sqrt(2)))·δ(0)[x]")
    assert run("--raw", "--cdf", "test/gaussianTailAtom.psi") == "[-1≤x]"
    assert run("--pmf", "test/stick.psi") == "p[r] = [r=2·log(2)-1]"
    assert run("--nonormalize", "test/constantAfterObservation.psi") == (
        "p[r] = 1/2·δ(log(2))[r]\nPr[error] = 1/4")
    assert run("--raw", "--nonormalize", "test/cobserveSum.psi") == (
        "[0≤x∧x≤1/2]·λ[x]·δ(-x+1/2)[y]")
    # T rejects half the draws in the last tenth of each mixture.
    assert run("--raw", "--nonormalize", "test/sve/tracking_query0.psi") == (
        "([0≤d∧d≤10]·(361/4000))·λ[d]")
    assert run("--raw", "--nonormalize", "test/condExponential.psi") == "exp(-2)·δ(18)[r]"
    assert run("--raw", "--nonormalize", "test/conditionalWaitMoment.psi") == "exp(-4)·δ(7/2)[r]"
    assert run("--raw", "--nonormalize", "test/renormalizeMarginal.psi") == "1/2·δ(1/2)[r]"
    assert run("--raw-error", mixed) == "2/3"
    assert run("--raw-error", "--nonormalize", mixed) == "1/2"
    assert run("--raw-error", bounds) == "1"
    assert run("--raw-error", "--noboundscheck", bounds) == "0"
    assert run("--raw-error", "--noboundscheck", mixed) == "2/3"
    assert run("--raw", "--expectation", "test/zeroweightobs.psi") == "⊥"
    # Disabling assertions cannot give an observation positive evidence.
    assert run("--raw", "--expectation", "--nocheck", "test/zeroweightobs.psi") == "⊥"
    assert run("--raw", "--expectation", "test/qsym/finite-empty-interval.psi") == "⊥"
    assert run("--raw", "--expectation", mixed) == "5"
    # Half the runs fail, a quarter are discarded, and a quarter return 5.
    assert run("--raw", "--expectation", "--nonormalize", mixed) == "5/4"
    assert run("--expectation", "test/typeAnnotation.psi") == "𝔼[x] = y+z"
    assert run("--kill", mean) == run(mean)
    assert "statement: " in run("--trace", posterior)
    assert "uniformInt(" in run("--distributions")
    assert run("--raw", "--expectation", "--integratedeltas", posterior) == "5/3"
    assert "∫" in run("--raw", "--expectation", "--nointegrate", posterior)
    assert "∫" in run("--raw", "--expectation", "--integratedeltas", "test/add_gauss.psi")
    assert "choose one" in run("--raw", "--raw-error", mean, error=True)
    assert "choose" in run("--outcomes", "--pdf", mean, error=True)
    assert "--outcomes" in run("--outcomes", "--presentation", mean, error=True)
    assert "real numbers" in run("--expectation", marginal, error=True)
    assert "unknown option" in run("--dp", mean, error=True)
    with tempfile.TemporaryDirectory() as tmp:
        # One more uniform draw checks that we keep the primitive
        # while descending through nested interval guards.
        sums = Path(tmp) / "gaussian-convolution.psi"
        sums.write_text("def main() ⇒ " + "uniform(0,1)+" * 4 + "gauss(0,1);", encoding="utf-8")
        check_gaussian_convolution(sums, 0, 4, 1, lambda x: sum(
            (-1)**k * math.comb(4, k) * max(x - k, 0)**3 for k in range(5)) / 6)
        proof = Path(tmp) / "Marginal.lean"
        assert run("--lean-qsym", proof, marginal) == run("--outcomes", marginal)
        assert proof.stat().st_size and "theorem" in proof.read_text(encoding="utf-8")
        assert run("--presentation", marginal) != run("--outcomes", marginal)
        assert run("--lean-qsym", proof, "--presentation", marginal) == run("--presentation", marginal)
        assert run("--pmf", "test/inferUniform.psi") == "p[r] = [r=Λ(x:ℝ). [0≤x∧x≤1]·λ[x]]"
        dependent = Path(tmp) / "capture.psi"
        dependent.write_text("def main(){x:=uniform(0,1);return infer(()=>gauss(x,1));}", encoding="utf-8")
        # The returned law varies with the draw, so it is not a single atom.
        assert not run("--raw", dependent).startswith("δ(")
        case = Path(tmp) / "coin.psi"
        case.write_text("def main() ⇒ if flip(1/2) then 0 else 1+main();", encoding="utf-8")
        assert run(case) == "p[r] = ∑(i:ℕ). (1/2)^(i+1)·δ(i)[r]"
        assert run("--pmf", case) == "p[r] = [r∈ℕ]·(1/2)^(r+1)"
        assert run("--pdf", case) == run(case)
        assert run("--raw", "--cdf", case) == "[0≤r]·(1-(1/2)^(⌊r⌋+1))"
        assert run("--expectation", case) == "𝔼[r] = 1"
        assert run("--raw", "--expectation", "test/geometricStride.psi") == "8"
        assert run("--raw", "--expectation", "test/qsym/geometric-while.psi") == "1"
        assert run("--raw", "--nonormalize", "test/geometric.psi") == "∑(i:ℕ). [i<11]·1/3·(2/3)^i·δ(i)[x]"
        stages = "test/geometricStages.psi"
        assert run("--pmf", stages) == "p[r] = [r∈ℕ]·((2/3)^(r+1)-(1/2)^(r+1))"
        assert run("--cdf", stages) == "p[r] = if r<0 then 0 else 1-2·(2/3)^(⌊r⌋+1)+(1/2)^(⌊r⌋+1)"
        case.write_text("def main(){ observe(flip(1/3)); return geometric(1/2)+geometric(1/3); }")
        assert run("--raw", "--nonormalize", case) == "∑(i:ℕ). (2/9·(2/3)^i-1/6·(1/2)^i)·δ(i)[r]"
        assert run("--raw", "--expectation", "--nonormalize", case) == "1"
        case.write_text("def main(){ x:=flip(1/2); return Marginal(x+x); }", encoding="utf-8")
        assert run(case) == "p[r] = δ(1/2·δ(0)+1/2·δ(2))[r]"
        case.write_text("def main() ⇒ sample(Marginal(flip(1/2)+flip(1/2)));", encoding="utf-8")
        assert run("--success", case) == "1/4·δ(0)+1/2·δ(1)+1/4·δ(2)"
        case.write_text("def affine(x:ℝ){ y:=x+2; return (x,y); }\n"
                        "def pick(x:ℝ,y:ℝ){ return y; }", encoding="utf-8")
        assert run(case) == ("affine:\np[x',y|x] = δ(x,x+2)[x',y]\n"
                             "pick:\np[y'|x,y] = δ(y)[y']")
        case.write_text("def main(x:ℝ){ observe(x>0); return x; }", encoding="utf-8")
        assert run(case) == "p[x'|x] = if 0<x then δ(x)[x'] else 0\nPr[error|x] = [x≤0]"
        case.write_text("def main(p:ℝ){ return flip(p); }", encoding="utf-8")
        assert run(case) == ("p[r|p] = if 0≤p∧p≤1 then p·δ(1)[r]+(-p+1)·δ(0)[r] else 0"
                             "\nPr[error|p] = [p<0∨1<p]")
        case.write_text("def main(x:ℝ){ return uniform(0,x); }", encoding="utf-8")
        assert run(case) == ("p[r|x] = if x=0 then δ(0)[r] else if 0<x then "
                             "([0≤r∧r≤x]·x⁻¹)·λ[r] else 0\nPr[error|x] = [x<0]")
        assert run("--raw-error", case) == "[x<0]"
        uniform_mean = run("--raw", "--expectation", case)
        assert "x·(1/2)" in uniform_mean and "∫" not in uniform_mean
        uniform_cdf = run("--raw", "--cdf", case)
        assert uniform_cdf == "[0≤x]·([x≠0]·([r<x∧0≤r]·(r·x⁻¹)+[x≤r])+[x=0∧0≤r])"
        case.write_text("def main(x:ℝ){ assert(x>0); return uniform(0,x); }", encoding="utf-8")
        assert run(case) == "p[r|x] = if 0<x then ([0≤r∧r≤x]·x⁻¹)·λ[r] else 0\nPr[error|x] = [x≤0]"
        case.write_text("def main(x:ℝ){ return uniform(0,1/x); }", encoding="utf-8")
        assert run(case) == "p[r|x] = if 0<x then ([0≤r∧r≤x⁻¹]·x)·λ[r] else 0\nPr[error|x] = [x≤0]"
        assert run("--raw-error", case) == "[x≤0]"
        case.write_text("def main(x:ℝ){ if flip(1/2) { assert(x>0); } return uniform(0,1); }", encoding="utf-8")
        assert run("--raw-error", case) == "[x≤0]·1/2"
        case.write_text("def main(a:ℝ,b:ℝ){ y:=gauss(a,b); return y; }", encoding="utf-8")
        gaussian = run(case)
        assert gaussian.startswith("p[y|a,b] = if b=0 then δ(a)[y] else if 0<b then ")
        assert "exp(" in gaussian and gaussian.endswith("·λ[y] else 0\nPr[error|a,b] = [b<0]")
        assert "∫" not in gaussian
        assert run("--expectation", case) == "𝔼[y|a,b,¬error] = if 0≤b then a else 0\nPr[error|a,b] = [b<0]"
        assert run("--raw", "--cdf", case) == "[0≤b]·([b≠0]·(1/2·erfc((a-y)·(1/2)·sqrt(2·b⁻¹)))+[b=0∧a≤y])"
        assert run("--expectation", "test/binomial2.psi") == (
            "𝔼[r|p,¬error] = if 0≤p∧p≤1 then 3·p else 0\nPr[error|p] = [p<0∨1<p]")
        tail = "test/exponential2.psi"
        assert run("--raw-error", tail) == "[β≤0]"
        assert run("--raw", "--expectation", tail) == "[0<β∧0<X]·exp(-β·X)+[0<β∧X≤0]"
        tail_cdf = run("--raw", "--cdf", tail)
        assert tail_cdf == "[0<β∧0<X]·(exp(-β·X)·[1≤r]+(-exp(-β·X)+1)·[0≤r])+[0<β∧X≤0]·[1≤r]"
        case.write_text("def main(p:ℝ){ return if flip(p) { 5 } else { 7 }; }", encoding="utf-8")
        choice = run(case)
        masses = run("--pmf", case)
        assert "[r=7]" in masses and "[r=5]" in masses and "δ" not in masses
        assert choice.startswith("p[r|p] = if 0≤p∧p≤1 then ")
        assert "δ(7)[r]" in choice and "δ(5)[r]" in choice and "∫" not in choice
        case.write_text("def main(x:ℝ){ observe(x>0); return uniform(0,1); }", encoding="utf-8")
        assert run("--raw-error", case) == "[x≤0]"
        assert run("--nonormalize", "--raw-error", case) == "0"
        square = "test/cobserveSquare2.psi"
        assert run("--raw", square) == "1/2·δ(-1)[x]+1/2·δ(1)[x]"
        assert run("--raw", "--pmf", square) == "1/2·[x=-1]+1/2·[x=1]"
        assert "exp(" in run("--nonormalize", "--raw", square)
        # A zero derivative at c=0 leaves the observation undefined. Keep
        # the domain explicit in both the returned measure and error mass.
        symbolic = "test/cobserveSquareArgument.psi"
        roots = "(1/2)·δ(-sqrt(c))[x]+(1/2)·δ(sqrt(c))[x]"
        assert run("--raw", symbolic) == f"guard(c≠0,[0<c]·({roots}))"
        assert run("--raw-error", symbolic) == "guard(c≠0,[c<0])"
        fixed = "test/qsym/cobserve-fixed-input.psi"
        assert run("--raw", fixed) == f"guard(c≠0,[0<c∧c≤4]·({roots}))"
        assert run("--raw-error", fixed) == "guard(c≠0,[4<c∨c<0])"
        assert run("--raw", "--expectation", fixed) == "guard(c≠0,0)"
        fixed_cdf = run("--raw", "--cdf", fixed)
        assert fixed_cdf == "guard(c≠0,[0<c∧c≤4]·((1/2)·[-sqrt(c)≤x]+(1/2)·[sqrt(c)≤x]))"
        assert "[-sqrt(c)≤x]" in fixed_cdf and "[sqrt(c)≤x]" in fixed_cdf


if __name__ == "__main__":
    check()
    print("PASS native PSI queries and CLI")
