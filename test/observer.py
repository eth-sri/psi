#!/usr/bin/env python3
"""Reproduce named PSI answers from the emitted program in standalone qsym."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
psi = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else root / "psi"
qsym = root / "qsym/build/qsym"


def run(*args):
    p = subprocess.run(args, cwd=root, capture_output=True, text=True, timeout=60)
    assert p.returncode == 0, (args[:2], p.stderr[-500:])
    return p.stdout.strip()


def same_atoms(left, right, axis):
    """Allow reordering only for explicit rational multiples of integer atoms."""
    atom = re.compile(
        r"[1-9][0-9]*(?:/[1-9][0-9]*)?·δ\((?:0|-?[1-9][0-9]*)\)\["
        + re.escape(axis) + r"\]"
    )
    terms = left.split("+")
    return (all(atom.fullmatch(term) for term in terms)
            and Counter(terms) == Counter(right.split("+")))


# Require the relevant source operations in the checked input. The independent
# observer must derive the answer without any access to the original PSI file.
def compare(name, axis, operations, markers=False, mean=False):
    source = f"test/{name}.psi"
    term = run(psi, "--emit-qsym", source)
    for op in operations:
        assert op in term, (name, op, term[:300])
    options = ["--markers"] if markers else []
    observed = run(qsym, "observe", *options, term)
    named = observed.replace("[x]", f"[{axis}]").replace("true", "1").replace("false", "0")
    if "λ[x]" in observed:
        named = re.sub(r"\bx\b", lambda _: axis, observed)
    answer = run(psi, "--raw", source)
    if axis:
        assert answer == named or same_atoms(answer, named, axis), (name, answer, named)
    else:
        # PSI prints only the coefficient on the unique unit value.
        assert observed == f"{answer}·δ()[x]", (name, answer, observed)
    assert run(psi, "--structural", source) == run(psi, source)
    if markers:
        assert run(psi, "--raw-error", source) == run(qsym, "observe", *options, "--error", term)
    if mean:
        assert run(psi, "--raw", "--expectation", source) == run(
            qsym, "observe", *options, "--expectation", term
        )
    print("PASS", name)


compare("whileBiasedWalk", "x", ["μ₀", "addD("], mean=True)
compare("whileSharedStart", "near", ["μ₀", "rangeD("], markers=True)
compare("whileEarlyReturn", "odd", ["μ₀", "addD("])
compare("whileObservedSteps", "x", ["μ₀", "zeroD("], markers=True)
compare("walkObservedRetry", "r", ["μ₀", "zeroD("], markers=True)
compare("geometricRecursion", "r", ["μ₀", "addD("], mean=True)
compare("bertrand", "whichBox", ["rangeD(", "bindD("], markers=True, mean=True)
compare("add_gauss_uniform", "z", ["lebesgueD(", "bindD("], mean=True)
compare("add_uniform2", "w", ["lebesgueD(", "bindD("], mean=True)
compare("add_distinct_uniforms", "x", ["lebesgueD(", "bindD("], markers=True, mean=True)
compare("cobserveSquare2", "x", ["maskedGraphD("], mean=True)
compare("qsym/defective-tree", "r", ["μ₀", "bindD("], mean=True)
compare("qsym/boolean-walk", "r", ["μ₀", "bindD("])
compare("shortcut", "y", ["rangeD(", "bindD("], markers=True)
compare("divbyzero2", "", ["rangeD(", "bindD("], markers=True)
compare("multiret2", "r", ["rangeD(", "bindD("], markers=True)
compare("uniformint_nested", "b", ["rangeD(", "bindD("], markers=True)

compare("fibonacci", "r", ["μ₀", " sub ", "bindD("])
compare("fibonacciChecked", "r", ["μ₀", " sub ", "bindD(", "zeroD("], markers=True)
compare("fibonacciCheckedLarge", "r", ["μ₀", " sub ", "bindD(", "zeroD("], markers=True, mean=True)
compare("geometricPGF", "r", ["sumD(", "weightD("], markers=True)
compare("geometricThirdMoment", "r", ["sumD(", "weightD("], markers=True)
compare("gaussExpectation", "r", ["lebesgueD(", "massD(", "bindD("])
compare("gauss_moments2", "r", ["lebesgueD(", "massD(", "bindD("])

compare("compare_gauss", "c", ["lebesgueD(", "bindD("], mean=True)
compare("badbernoulli", "y", ["lebesgueD(", "zeroD("], markers=True, mean=True)
compare("exponential", "y", ["lebesgueD(", "exp("], mean=True)
compare("floor_continuous", "r", ["floor(", "lebesgueD("], mean=True)
compare("uniformProductReverse", "r", ["lebesgueD(", "bindD("], mean=True)
compare("zeroweightobs6", "x", ["lebesgueD(", "rangeD("], markers=True)
compare("geometric", "x", ["zeroD(", "sumD("], markers=True, mean=True)
compare("fibonacciLarge", "r", ["μ₀", " sub ", "bindD("], mean=True)
