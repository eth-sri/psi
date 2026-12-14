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


def check(tmp):
    two = tmp / "two.psi"
    two.write_text("def main() ⇒ flip(1/2) + flip(1/2);\n", encoding="utf-8")
    proof = tmp / "Two.lean"
    output, code = export(proof, two)
    law = re.sub(r"\s+|\[[^\]]*\]", "", output.split("=")[-1])
    assert law == "1/4·δ(0)+1/2·δ(1)+1/4·δ(2)", output
    assert definition(code, "source").group().count("flip") == 2
    assert "#qsym_check_axioms reported" in code
    lean(proof)
    tamper(tmp / "WrongSource.lean", code, "source", r"1\s*/\s*2", "1 / 3", "translation")
    tamper(tmp / "WrongAnswer.lean", code, "answer", r"nat\s+2\b", "nat 7", "answer_eq")
    tamper(tmp / "WrongWeight.lean", code, "displayed", r"1\s*/\s*4", "1 / 3", "reported")

    # A failed request must preserve a previous export and must never downgrade
    # the requested guarantee to the translation-only --lean-qsym certificate.
    for args in [("--nocheck", two), ("--lean-qsym", proof, two),
                 ("test/parameterized.psi",)]:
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

    # Repeated observation of a shared sample contributes evidence only once.
    shared = tmp / "shared.psi"
    shared.write_text("def main() { x := flip(2/3); observe(x); observe(x); return x; }\n",
                      encoding="utf-8")
    _, conditioned = export(tmp / "Shared.lean", shared)
    body = definition(conditioned, "source").group()
    assert body.count("flip") == 1 and body.count("observe") == 2, body
    assert re.search(r"qsym_normalize\s+\(?2\s*/\s*3", conditioned)

    cases = [
        ("geometricRecursion", (), ("recursive", "flip")),
        ("qsym/geometric-while", ("--presentation",), ("whileLoop", "flip")),
        ("add_gauss", ("--presentation",), ("gauss 1 2", "gauss 2 3")),
        ("marginalTwoFlips", (), ("marginal", "flip")),
        ("expectationTwoFlips", (), ("expectation", "flip")),
        ("qsym/assert-observe", ("--success",), ("check", "observe")),
    ]
    for name, flags, expected in cases:
        _, code = export(tmp / "Program.lean", f"test/{name}.psi", *flags)
        source = " ".join(definition(code, "source").group().split())
        assert all(part in source for part in expected), (name, source)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
    print("PSI source certificates and endpoint checks passed")
