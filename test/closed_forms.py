#!/usr/bin/env python3
"""Check exact one-line CLI results recorded in PSI source comments.

A test may have one stand-alone // qsym <view>: <result> line per view.
Legacy // expected: annotations describe a different output language.
"""

import argparse
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
TEST = ROOT / "test"
VIEWS = {
    "expected": (),
    "success": ("--success",),
    "error-mass": ("--error-mass",),
    "expectation": ("--expectation", "--raw"),
    "raw-error": ("--raw-error",),
}
# Λ introduces a measure and λ[x] is Lebesgue measure. Both can occur in a
# closed density. A residual sum, integral, fixed point or bind is not closed.
RESIDUAL = re.compile(
    r"[∫∑∏μ⊥]|(?:λ|\b(?:fix|sumD|bindD|massD|maskedGraphD|undefined|guard|seq|domain))\s*\("
)


def cases(paths):
    # Keep the original PSI corpus first even when paths are passed explicitly.
    for path in sorted(paths, key=lambda p: (TEST / "qsym" in p.parents, p)):
        seen = set()
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            line = line.strip()
            if not line.startswith("// qsym "):
                continue
            view, _, expected = line[len("// qsym "):].partition(":")
            expected = expected.strip()
            if view not in VIEWS or view in seen or not expected:
                raise ValueError(f"{path}:{number}: invalid or duplicate qsym expectation")
            seen.add(view)
            yield path, view, expected


def check(psi, path, view, expected):
    run = subprocess.run([psi, *VIEWS[view], path], cwd=ROOT, timeout=60,
                         capture_output=True, text=True, encoding="utf-8")
    if run.returncode or run.stderr:
        raise ValueError(f"exit {run.returncode}: {run.stderr.strip()}")
    if run.stdout != expected + "\n":
        raise ValueError(f"expected {expected!r}, got {run.stdout[:600]!r}")
    if RESIDUAL.search(run.stdout):
        raise ValueError(f"result still contains a residual operation: {expected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--psi", type=Path, default=ROOT / "psi")
    parser.add_argument("files", nargs="*", type=Path, help="default: all test/**/*.psi")
    args = parser.parse_args()
    psi = args.psi.resolve()
    paths = {p.resolve() for p in args.files} or TEST.rglob("*.psi")
    try:
        tests = list(cases(paths))
    except (OSError, ValueError) as error:
        parser.error(str(error))
    if not tests:
        parser.error("no qsym expectations found")
    failures = 0
    for path, view, expected in tests:
        try:
            check(psi, path, view, expected)
        except (OSError, ValueError, subprocess.TimeoutExpired) as error:
            print(f"FAIL {path} ({view}): {error}", file=sys.stderr)
            failures += 1
    print(f"Closed forms: {len(tests)-failures} passed, {failures} failed")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
