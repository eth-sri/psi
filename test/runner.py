#!/usr/bin/env python3
"""Exercise the D runner in isolation, including failures PSI should never emit."""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile


RUNNER = Path(sys.argv[1]).resolve()
FAKE_PSI = '''#!/usr/bin/env python3
import json
import os
from pathlib import Path
import sys
import time

path = Path(sys.argv[-1])
args = tuple(sys.argv[1:-1])
if os.environ.get("PSI_TEST_STRUCTURAL") == "1":
    assert args[0] == "--structural" and args.count("--structural") == 1
    args = args[1:]
if path.stem in {"invalid", "badline", "missingline", "badmessage", "badfile"}:
    assert args == ("--error-json",)
    source = "another.psi" if path.stem == "badfile" else str(path)
    error = {"message": "invalid program", "severity": "error", "source": source,
             "start": {"line": 3 if path.stem == "badline" else 2}}
    print(json.dumps([error]), file=sys.stderr)
    sys.exit(1)
if path.stem.startswith("pair"):
    # A serial runner cannot pass this rendezvous. Delay the earlier result
    # so it finishes last and verify that the reports stay in suite order.
    path.with_suffix(".ready").touch()
    while len(list(path.parent.glob("pair*.ready"))) < 2:
        time.sleep(.01)
    if path.stem == "pair1":
        time.sleep(.15)
if path.stem == "usage":
    print("error: unknown option", file=sys.stderr)
    sys.exit(1)
if path.stem == "timeout":
    time.sleep(10)
if path.stem == "warning":
    print("unexpected warning", file=sys.stderr)
if path.stem == "extra":
    print("unexpected output")
if path.stem == "longout":
    print("a" * 1022 + "∫")
if path.stem == "longerr":
    print("b" * 4095 + "𝔹", file=sys.stderr)
if path.stem in {"exact", "overflow"}:
    print("c" * 1024 + "ℝ")
    if path.stem == "overflow":
        print("δ")
    sys.exit(0)
if path.stem in {"series", "nested", "constant", "partial", "guarded", "axis", "fixed", "closure", "openbody"}:
    print(path.read_text(encoding="utf-8").split("expected: ")[1])
    sys.exit(0)
if path.stem == "residual":
    print("sumD(d)")
    sys.exit(0)

results = {
    ("--raw",): "δ(1)[r]",
    ("--noboundscheck", "--raw"): "δ(2)[r]",
    ("--outcomes",): "δ(1:ℝ)",
    ("--success",): "δ(1)",
    ("--error-mass",): "0",
    ("--raw-error",): "0",
    ("--expectation", "--raw"): "1",
}
print(results[args], end="" if path.stem == "newline" else chr(10))
sys.exit(1 if path.stem == "exit" else 0)
'''


def check(root):
    suite = root / "test"
    (suite / "qsym").mkdir(parents=True)
    (suite / "runtests.d").touch()
    (suite / "legacy-expected.txt").write_text("pending.psi\n")
    psi = root / "test compiler"
    psi.write_text(FAKE_PSI, encoding="utf-8")
    psi.chmod(0o755)

    def case(name, source):
        (suite / name).write_text(source, encoding="utf-8")

    def run(*args, status=0, cwd=root):
        result = subprocess.run([RUNNER, "--psi", psi, *args], cwd=cwd, timeout=20,
                                env=dict(os.environ, PSI_TEST_STRUCTURAL=str(int("--structural" in args))),
                                capture_output=True, text=True, encoding="utf-8")
        assert result.returncode == status, result
        if status == 0:
            assert not result.stderr, result
        return result.stdout + result.stderr

    # Only the individual execution times should differ between worker counts.
    def stable(output):
        return re.sub(r" \([0-9]+ms\)$", "", output, flags=re.MULTILINE)

    inline = "return x; // expected: δ(1)[r]\n"
    case("z with spaces.psi", inline + """// qsym success: δ(1)
// qsym error-mass: 0
// qsym raw-error: 0
// qsym expectation: 1
""")
    case("qsym/a.psi", """// args: --dp
return x; // expected: different legacy spelling
// qsym expected: δ(1:ℝ)
""")
    case("flags.psi", '// args: --noboundscheck --dp\n// return y; // expected: disabled\n'
                      'return get("a//b"); // expected: δ(2)[r]')
    case("invalid.psi", "// compilation errors\nreturn x; // error: invalid program")
    case("skip.psi", "// -*- mode: psi -*-\n//skipped\n// expected: invalid")
    case("pending.psi", "return x; // expected: old spelling\n// qsym error-mass: 0")
    case("unknown.psi", "return 1;")
    case("todo.psi", "return 1; // expected: TODO: 2")

    report = run()
    assert "TOTAL: 8  passed: 4  skipped: 1  regressions: 0  TODOs: 2  unspecified: 1" in report, report
    assert "Checks: 9 passed, 0 failed" in report, report
    assert report.index("z with spaces.psi") < report.index("qsym/a.psi")
    # This suite covers every check flag, including diagnostics, source
    # arguments and the projections retained for a pending expectation.
    structural = run("--structural", "--jobs=3")
    assert stable(report) == stable(structural), (report, structural)
    report = run("qsym/a.psi", "z with spaces.psi", cwd=suite)
    assert "TOTAL: 2  passed: 2" in report and "Checks: 6 passed" in report, report
    assert report.index("z with spaces.psi") < report.index("qsym/a.psi")
    report = run("--todo")
    assert "pending.psi" in report and "unknown.psi" in report and "a.psi" not in report

    assert "passed: 3  skipped: 4" in run("--valid", "--jobs=3")
    for option in ("--jobs=0", "--jobs=-1", "--jobs=foo", "--color=maybe"):
        run(option, status=2)
    for name in ("pair1.psi", "pair2.psi"):
        case(name, inline)
    pair = run("--jobs=2", "--timeout=4", "pair2.psi", "pair1.psi", "pair1.psi")
    assert "TOTAL: 2  passed: 2" in pair and "\033[" not in pair, pair
    assert pair.index("pair1.psi") < pair.index("pair2.psi"), pair
    assert "\033[" in run("--color=always", "flags.psi")
    assert "\033[" not in run("--no-color", "flags.psi")
    assert "\033[" not in run("--color=never", "flags.psi")

    # Automatic terminal colors and in-place progress must not leak into logs.
    if os.name == "posix":
        import pty
        def terminal(**options):
            master, slave = pty.openpty()
            try:
                env = dict(os.environ, NO_COLOR="", EMACS="", TERM="xterm")
                env.update(options)
                subprocess.run([RUNNER, "--psi", psi, "flags.psi"], cwd=root, env=env,
                               stdout=slave, check=True, timeout=10)
                import select
                assert select.select([master], [], [], 3)[0]
                return os.read(master, 4096)
            finally:
                os.close(slave)
                os.close(master)
        tty = terminal()
        assert b"\033[" in tty and b"running" in tty and b"passed" in tty, tty
        assert b"\033[" not in terminal(NO_COLOR="1")
        assert b"\033[" not in terminal(TERM="dumb")
        assert b"\033[" not in terminal(EMACS="t")

    for name in ("extra", "exit", "warning", "newline", "timeout"):
        case(name + ".psi", inline)
    case("wrong.psi", "// expected: 2")
    case("series.psi", "// expected: ∑(i:ℕ). 1/3·(2/3)^i·δ(4+2·i)[r]")
    assert "passed: 1" in run("series.psi")
    case("partial.psi", "// expected: guard(c≠0,δ(c)[r])")
    assert "passed: 1" in run("partial.psi")
    case("guarded.psi", "// expected: guard(c≠0,massD(d))")
    case("axis.psi", "// expected: δ(3)[μ]")
    assert "passed: 1" in run("axis.psi")
    case("closure.psi", "// expected: δ(λ(x:ℝ). δ(x))[f]")
    assert "passed: 1" in run("closure.psi")
    case("openbody.psi", "// expected: δ(λ(x:ℝ). massD(d))[f]")
    case("fixed.psi", "// expected: μ₀(d:Distribution(ℝ)). d")
    case("nested.psi", "// expected: ∑(i:ℕ). (∑(j:ℕ). f(i,j))·δ(i)[x]")
    case("constant.psi", "// expected: ∑(i:ℕ). (1/2)^i·δ(3)[x]")
    case("residual.psi", "// expected: sumD(d)")
    case("duplicate.psi", "// qsym success: 1\n// qsym success: 2")
    case("usage.psi", "// compilation error")
    case("missing.psi", "// compilation error")
    case("badline.psi", "// compilation error\nreturn x; // error")
    case("missingline.psi", "// compilation errors\nx; // error\ny; // error")
    case("badmessage.psi", "// compilation error\nreturn x; // error: different")
    case("badfile.psi", "// compilation error")
    case("typo.psi", "// qsym expect: 1")
    report = run("--timeout=1", "--bad", status=1)
    parallel = run("--timeout=1", "--jobs=3", "--bad", status=1)
    # Check the order of failures and their diagnostics, too.
    assert stable(report) == stable(parallel), (report, parallel)
    assert "regressions: 20" in report and "test/qsym/a.psi" not in report, report
    for message in ("expected 2", "timed out", "residual operation", "duplicate",
                    "unknown view", "expected a source error", "unexpected warning",
                    "unexpected error on line 3", "missing errors on lines", "expected different",
                    "unexpected diagnostic"):
        assert message in report, report

    # Both limits land inside multibyte characters. Decoding the runner's
    # output as strict UTF-8 must work, and an extra character after an
    # otherwise exact long result still has to cause a mismatch.
    for name in ("longout", "longerr"):
        case(name + ".psi", inline)
    for name in ("exact", "overflow"):
        case(name + ".psi", "// expected: " + "c" * 1024 + "ℝ")
    report = run("--jobs=3", "longout.psi", "longerr.psi", "exact.psi", "overflow.psi", status=1)
    assert "TOTAL: 4  passed: 1  skipped: 0  regressions: 3" in report, report
    assert "passed test/exact.psi" in report and report.count("[truncated]") == 3, report


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(folder))
    print("PASS native test runner")
