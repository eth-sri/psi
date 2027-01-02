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
proof = None
if "--lean" in args:
    assert args[-2] == "--lean" and args.count("--lean") == 1
    proof = Path(args[-1])
    args = args[:-2]
    assert not proof.exists() and args != ("--error-json",)
    kind = path.read_text(encoding="utf-8").splitlines()[-1]
    if kind == "// proof timeout":
        (proof.parent / "PsiProof_incomplete.lean").touch()
        if os.name == "posix":
            # Model the compiler waiting for Lean. The child holds a lock
            # until the runner has terminated the whole invocation.
            import fcntl
            if os.fork() == 0:
                with path.with_suffix(".lock").open("w") as lock:
                    fcntl.flock(lock, fcntl.LOCK_EX)
                    time.sleep(10)
                os._exit(0)
        time.sleep(10)
    if kind != "// no proof":
        claims = ["namespace QSym.PSIProof", "noncomputable def source : Unit := ()",
                  "#qsym_check_axioms sourceSound"]
        if kind != "// source only":
            claim = "expected" if "--expectation" in args else (
                    "reportedError" if "--error-mass" in args else "reported")
            if "--raw-error" in args:
                claims.append("noncomputable def errorProbability : ℝ := 0")
            claims.append("#qsym_check_axioms " + claim)
        if kind == "// translation only":
            claims = claims[2:]
        proof.write_text(chr(10).join(["-- " + str(path), *claims, ""]), encoding="utf-8")
    if kind == "// lean failed":
        print("Lean rejected the proof", file=sys.stderr)
        sys.exit(1)
    if kind == "// result changed":
        print("δ(7)[r]")
        sys.exit(0)
elif path.read_text(encoding="utf-8").endswith("// ordinary changed"):
    print("δ(9)[r]")
    sys.exit(0)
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
if path.stem.startswith("scan"):
    view, body = path.read_text(encoding="utf-8").splitlines()[0][3:].split(": ", 1)
    assert args == {"expected": ("--raw",), "qsym pmf": ("--pmf", "--raw"),
                    "qsym success": ("--success",),
                    "qsym expectation": ("--expectation", "--raw")}[view]
    print(body)
    sys.exit(0)
if path.stem.startswith("undefined"):
    assert args == ("--raw",)
    print("undefined(Distribution(ℝ))")
    sys.exit(0)
if path.stem == "slope":
    print("δ(derivR(f)(0))[r]")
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
    for option in ("--jobs=0", "--jobs=-1", "--jobs=foo", "--color=maybe",
                   "--lean-primary", "--lean=", "--lean"):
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

    # A missing law needs its own typed annotation and the same checked
    # projection as a defined law, even with --lean-primary.
    case("undefined.psi", "return x; // expected undefined: Distribution(ℝ)")
    report = run("--lean", root / "missing", "--lean-primary", "undefined.psi")
    assert "Lean: 1 certified, 0 failed" in report, report
    case("undefinedRaw.psi", "// expected: undefined(Distribution(ℝ))")
    case("undefinedType.psi", "// expected undefined: Distribution(ℕ)")
    case("undefinedNested.psi", "// expected undefined: Distribution(massD(d))")
    case("slope.psi", "// expected: δ(derivR(f)(0))[r]")
    report = run("undefinedRaw.psi", "undefinedType.psi", "undefinedNested.psi", "slope.psi", status=1)
    assert "regressions: 4" in report and report.count("residual operation") == 2, report
    assert "expected a scalar distribution type" in report and "expected undefined(Distribution(ℕ))" in report, report

    # The fake compiler echoes even deliberately bad annotations. Only
    # the runner's residual check distinguishes these cases.
    finite = "∑(k:ℕ). [k<2^n]·(1/2)^n·"
    guard = "[n=0∨(0≤p∧p≤1)]·"
    atom = "5·3^n+4·radix(3,n,k)"
    mean = "if n=0∨(0≤p∧p≤1) then p·n else ⊥"
    row = "(∏(i<n). ((1-1/2^(i+1))·δ(0)[r[i]]+1/2^(i+1)·δ(1)[r[i]]))"
    second = "(∏(i<m). ([0≤s[i]∧s[i]≤1]·λ[s[i]]))"
    scalar = "([-1/2≤p∧p≤3/2]·1/2·λ[p])"
    deterministic = "(δ([(j+2) for j in 0..n])[t])"
    density = "∏(i<n). (1/2·([0≤r[i]∧r[i]≤2]+[r[i]=1])·λ[r[i]])"
    indexed = "∏(j<m). (((sqrt(2·π)⁻¹·exp(-1/2·(s[j]-j)^2):ℝ))·λ[s[j]])"
    shared = "∏(i<n). (([0≤r[i]₁∧r[i]₁≤1])·λ[r[i]₁]·δ(r[i]₁)[r[i]₂])"
    coin = "(1/2·δ(0)[x[i]]+1/2·δ(1)[x[i]])"
    interval = "[0≤y[i]∧y[i]≤1/(2·i+3)]·(2·i+3)·λ[y[i]]"
    joint = f"∏(i<n). ({coin}·{interval})"
    split = "[p≤1]·(∑(k:ℕ). [k≤[2≤n]·(n sub 1)]·p^k·δ(k)[r])"
    cells = "(∑(k:ℕ). [k<3]·choose(i+3,k)·(3-k)^(i+2))"
    passage = "∑(i:ℕ). i·" + cells + "/(i+3)!·δ(1+2·i+i^2)[r]"
    geom = "∑(i:ℕ). (1/2)^(i+1)·"
    visits = geom + "(∑(j:ℕ). 2/3·(1/3)^j·δ(i,j)[r])"
    bit = "∑(b:ℕ). [b≤1]·(1/3)^b·(2/3)^(1-b)·"
    fair_bit = "∑(c:ℕ). [c≤1]·1/2·"
    mixture = bit + "(" + geom + "δ(i+b,b)[r])"
    trials = geom + "(∑(k:ℕ). [k≤i]·choose(i,k)·(1/3)^k·(2/3)^(i-k)·δ(k)[x])"
    fair = trials.replace("(1/3)^k·(2/3)^(i-k)", "(1/2)^i")
    misses = trials.replace("δ(k)[x]", "(∑(j:ℕ). [j≤(i-k)]·choose((i-k),j)·(1/2)^(i-k)·δ(j)[x])")
    residuals = misses.replace("δ(j)[x]", "(∑(l:ℕ). [l≤((i-k)-j)]·choose(((i-k)-j),l)·(1/2)^((i-k)-j)·δ(l)[x])")
    extra = trials.replace("δ(k)[x]",
        "(∑(j:ℕ). [j≤(i-k)+1]·choose((i-k)+1,j)·(1/2)^((i-k)+1)·δ(j)[x])")

    def counted(expr):
        return geom + f"(∑(k:ℕ). [k≤{expr}]·choose({expr},k)·(1/2)^({expr})·δ(k)[x])"

    shifted = f"// expected: {geom}δ(i+n,)[r]\n"
    case("scanShift.psi", shifted + "def main(\n  t:ℕ, n : ℕ\n) { return [n]; }")
    case("scanCapture.psi", shifted + "def main(n:ℕ, i:ℕ) { return [n]; }")
    case("scanComment.psi", shifted + "// def main(n:ℕ) {}\ndef main() {}")
    run("scanShift.psi")
    report = run("scanCapture.psi", "scanComment.psi", status=1)
    assert report.count("residual operation") == 2, report
    bounded = "∑(i:ℕ). [i≤n]·choose(n,i)·(1/2)^n·max(i-2,0)"
    case("scanMeanParts.psi", f"// qsym expectation: ({bounded},({bounded},n))\ndef main(n:ℕ) {{ return [n]; }}")
    case("scanMeanEscape.psi", f"// qsym expectation: ({bounded},i)\ndef main(n:ℕ) {{ return [n]; }}")
    case("scanMeanCapture.psi", f"// qsym expectation: (n,{bounded})\ndef main(n:ℕ,i:ℕ) {{ return [n]; }}")
    run("scanMeanParts.psi")
    errors = run("scanMeanEscape.psi", "scanMeanCapture.psi", status=1)
    assert errors.count("residual operation") == 2, errors
    closed = [
        ("expected", "guard(exp(t)<2,δ((-1/2·exp(t)+1)⁻¹·(1/2))[r])"),
        ("expected", "guard(exp(t)<3/2,δ((-2/3·exp(t)+1)⁻¹·(1/3))[r])"),
        ("expected", "guard(0≤t∧max(0,t)<2,δ(t,t)[x,y])"),
        ("qsym expectation", "guard(1/2·exp(t)<1,(-1/2·exp(t)+1)⁻¹·(1/2))"),
        ("expected", geom + "δ(i,)[r]"),
        ("expected", geom + "δ(i,i,2·i+1)[r]"),
        ("expected", visits),
        ("expected", mixture),
        ("qsym success", mixture.replace("[r]", "")),
        ("expected", geom + "(" + fair_bit + "δ(c·i,i)[y,z])"),
        ("expected", fair_bit + "(" + mixture.replace("δ(i+b,b)", "δ(i+c,b,c)") + ")"),
        ("expected", trials),
        ("expected", counted("i+1")),
        ("expected", counted("max(i-2,0)+1")),
        ("expected", counted("modZ(i-2,3)+1")),
        ("expected", counted("divN(modZ(i,i+1),2)+1")),
        ("expected", counted("divN(max(i-(1+2),0)+1,2)·2")),
        ("expected", counted("divN(2·i+3,(i+1)·2)+1")),
        ("expected", counted("choose(i,2)·(i+2)")),
        ("expected", extra),
        ("expected", misses),
        ("expected", residuals),
        ("expected", fair),
        ("expected", trials.replace("δ(k)[x]", "δ(i,k)[x,y]")),
        ("expected", trials.replace("δ(k)", "δ([i=0]·3+[0<i]·k)")),
        ("expected", trials.replace("δ(k)", "δ([k≠0∧k≤i]·k)")),
        ("expected", fair_bit + "(" + fair.replace("δ(k)", "δ(k+c)") + ")"),
        ("qsym success", visits.replace("[r]", "")),
        ("expected", visits.replace("i,j)[r]", "i+j,2·i+7)[x,y]")),
        ("expected", visits.replace("δ(i,j)[r]", "δ(j,i,i)[r]")),
        ("expected", visits.replace("δ(i,j)[r]", "δ((i,j),(j,i))[r₁,r₂]")),
        ("expected", visits.replace("δ(i,j)[r]", "δ((i+j)·i,(j,))[r]")),
        ("expected", visits.replace("δ(i,j)[r]", "δ(i+j)[r]")),
        ("expected", visits.replace("δ(i,j)[r]", "(∑(k:ℕ). 1/4·(3/4)^k·δ(i+k,j)[r])")),
        ("expected", passage),
        ("expected", "∑(i:ℕ). i/(i+1)!·δ(i^3)[r]"),
        ("qsym expectation", "2+∑(k:ℕ). [k<3]·exp(3-k)/k!"),
        ("qsym expectation", "2+3·(∑(k:ℕ). [k<3]·exp(3-k)/k!)"),
        ("qsym expectation", "∑(k:ℕ). [k<5]·(-1)^k·(5-k)^k·exp(5-k)/k!"),
        ("expected", split + "+[1<p]·δ(0)[r]"),
        ("qsym pmf", "[r.length=n]·∏(i<n). ((2·2^i)⁻¹·[r[i]=1])"),
        ("expected", joint),
        ("expected", f"∏(i<n). (({interval})·{coin}·(δ(i)[z[i]]))"),
        ("expected", f"∏(i<n). ({coin}·{coin.replace('x', 'y')})"),
        ("expected", f"{density[:-1]}·[0≤y[i]∧y[i]≤1]·λ[y[i]])"),
        ("expected", f"∏(i<n). ([i≤x[i]∧x[i]≤i+1]·λ[x[i]]·{interval})"),
        ("expected", f"∏(i<n). ({coin})"),
        ("expected", f"∏(i<n). (δ(i)[z[i]]·δ(i+1)[x[i]]·{interval})"),
        ("expected", f"{shared[:-1]}·{interval})"),
        ("expected", f"({joint})·{second}·{scalar}"),
        ("expected", density),
        ("expected", indexed),
        ("expected", shared),
        ("expected", f"({density})·({indexed})"),
        ("expected", f"({shared})·({indexed})"),
        ("expected", "∏(i<n). (2/3·δ(i+2)[r[i]]+1/3·δ(i)[r[i]])"),
        ("expected", "∏(i<n). (δ(false,i+2)[r[i]])"),
        ("expected", "∏(i<n). δ(i+1)[r[i]]"),
        ("expected", "∏(i<n). (δ(i)[r[i]₁]·δ(2·r[i]₁)[r[i]₂]·δ(r[i]₁+r[i]₂)[r[i]₃])"),
        ("expected", "∏(j<m). (([j≤s[j]∧s[j]<j+1]+[s[j]=j+2])·λ[s[j]])"),
        ("expected", f"{row}·{scalar}"),
        ("expected", f"{scalar}·{row}"),
        ("expected", f"{row}·{second}·{scalar}"),
        ("expected", f"{second}·{deterministic}"),
        ("expected", f"{row}·(∏(j<n). (δ(1)[s[j]]))"),
        ("expected", "∑(i:ℕ). (1/4)^(3/2)·(3/4)^i·(∏(j<i). (3/2+j)/(1+j))·δ(i)[r]"),
        ("expected", "∑(k:ℕ). (∏(j<k). (j+2)/(j+1))·(1/2)^k·δ(1+2·k)[r]"),
        ("expected", "(∏(i<2). (1/2·δ(0)+1/2·δ(1)))[x,y]"),
        ("expected", "∏(i<n). (1/2·δ(0)[r[i]]+1/2·δ(1)[r[i]])"),
        ("expected", "∏(i<n). ((1-i/n)·δ(0)[r[i]]+i/n·δ(1)[r[i]])"),
        ("expected", "∏(j<n). ((n-j)/(n+1)·δ(0)[r[j]]+(j+1)/(n+1)·δ(1)[r[j]])"),
        ("qsym pmf", "[r.length=n]·∏(i<n). ((1-i/n)·[r[i]=0]+i/n·[r[i]=1])"),
        ("qsym pmf", "∏(j<2). (1/3·[(x,y)[j]=0]+2/3·[(x,y)[j]=1])"),
        ("expected", "∏(i<n). ([0≤r[i]∧r[i]≤1]·λ[r[i]])"),
        ("expected", "∏(j<n). ([-1/2≤r[j]∧r[j]≤3/2]·(1/2)·λ[r[j]])"),
        ("expected", "∏(i<n). ([i≤r[i]∧r[i]≤i+1]·λ[r[i]])"),
        ("expected", "∏(i<n). (([i≤r[i]∧r[i]≤2·i+1]·(1/(i+1)))·λ[r[i]])"),
        ("expected", "∏(i<n). ((sqrt(2·π)⁻¹·exp(-1/2·(r[i]-1)^2))·λ[r[i]])"),
        ("expected", "∏(i<n). (1/2·exp(-abs(r[i]))·λ[r[i]])"),
        ("expected", "∏(i<n). ([0≤r[i]]·2·exp(-2·r[i])·λ[r[i]])"),
        ("expected", "∏(i<n+divN(n,m+1)). (δ(0)[r[i]])"),
        ("expected", "∑(i:ℕ). [i<2^logN(2,n)]·(1/2)^i·δ(2^i)[r]"),
        ("expected", "∑(i:ℕ). 1/3·(2/3)^i·δ(4·(-1/2)^i-2)[r]"),
        ("qsym pmf", "∑(i:ℕ). (1/2)^(i+1)·[r=3·2^i+1]"),
        ("expected", "∏(i<floorN(log(abs(x)+1)/2)). (δ(0)[r[i]])"),
        ("expected", "∑(k:ℕ). [k≤divN(n,2)]·choose(divN(n,2),k)·(1/2)^divN(n,2)·δ(k)[r]"),
        ("expected", "∏(k<n·(n+2)^m). (δ(1)[r[k]])"),
        ("qsym pmf", "[r.length=n]·∏(i<n). (1/3·[r[i]=0]+2/3·[r[i]=1])"),
        ("expected", "∑(i:ℕ). (1/2)^(i+1)·δ(7+i)[r]"),
        ("expected", "∑(i:ℕ). 1/3·(2/3)^i·δ(-3/2+1/2·i)[r]"),
        ("expected", "∑(i:ℕ). (1/2)^(i+1)·δ(2-3·i)[r]"),
        ("expected", "∑(i':ℕ). (1/2)^(i'+1)·δ(-i')[i]"),
        ("expected", "∑(k₁:ℕ). [k₁≤n]·choose(n,k₁)·(1/2)^n·δ(k₁)[r]"),
        ("expected", "∑(k:ℕ). [k<40]·exp(-k)·(∑(j:ℕ). [j<40]·exp(-j))⁻¹·δ(k+1)[r]"),
        ("qsym pmf", "∑(k:ℕ). [k<40]·exp(-k)·(∑(j:ℕ). [j<40]·exp(-j))⁻¹·[r=k+1]"),
        ("expected", "∑(k:ℕ). choose(n,k)·(1/2)^n·δ(k)[r]"),
        ("expected", "∑(k₁:ℕ). choose(divN(k,2),k₁)·(1/2)^divN(k,2)·δ(3+2·k₁)[r]"),
        ("qsym pmf", "∑(k:ℕ). choose(n,k)·(1/2)^n·[r=3+2·k]"),
        ("expected", guard + finite + "δ(" + atom + ")[r]"),
        ("qsym pmf", guard + finite + "[r=" + atom + "]"),
        ("qsym pmf", "[r∈ℕ∧r<2^n]·(1/2)^n"),
        ("qsym expectation", mean),
    ]
    ramp = "(∑(k:ℕ). [k≤n]·(-1)^k·choose(n,k)·(max(x-k,0)^n-max(x-k-1/2,0)^n))"
    bits = ("(∑(b:𝔹^n). (-1)^(∑(i:ℕ). [i<n]·b[i])"
            "·max(x-(∑(i:ℕ). [i<n]·b[i]·(1/2)^i),0)^(n-1))")
    endpoints = "(∑(b:𝔹^3). (∑(i:ℕ). [i<3]·b[i]·[1,2,3][i]))"
    nested = "(∑(k:ℕ). [k≤n+1]·(∑(j:ℕ). [j<k]·(x-j)^k))"
    closed += [
        ("expected", "(∑(k:ℕ). [k≤n]·erf((x-k)/sqrt(2)))·λ[x]"),
        ("expected", f"1/2·δ(0)[x]+1/2·{ramp}·λ[x]"),
        ("expected", f"(1/2)^(n+1)·δ(0)[x]+(1/2)^n·{ramp}·λ[x]"),
        ("expected", f"if n=0 then 1/3·δ(1)[x]+2/3·{ramp}·λ[x] else δ(0)[x]+δ(1)[x]+{bits}·λ[x]"),
        ("expected", "if n=0 then [0≤x∧x≤1/2]·2·λ[x] else "
                     f"([0≤x∧x≤1/2+n]·{ramp}/(n!·1/2))·λ[x]"),
        ("expected", f"if n=0 then {endpoints}·λ[x] else ({ramp}+{nested})·λ[x]"),
        ("expected", "if n=0 then δ(0)[x] else if n=1 then [0≤x∧x≤1]·λ[x] else "
                     f"({bits}/((n-1)!·(1/2)^(n·(n-1)/2)))·λ[x]"),
        ("expected", f"(∑(k:ℕ). [k≤(n+1)]·choose(n+1,k)·{endpoints})·λ[x]"),
        ("expected", "if n=0 then 1/2·δ(0)[x]+1/2·δ(1)[x] else (∑(k:ℕ). [k<n]·max(x-k,0))·λ[x]"),
        ("expected", "([0≤x∧x≤n]·(∑(k:ℕ). [k<n]·(-1)^k·choose(n,k)·max(x-k,0)^(n-1))/(n-1)!)·λ[x]"),
    ]
    rejected = [
        ("expected", "guard(exp(massD(d))<2,δ(0)[r])"),
        ("expected", "guard(exp(t)≤defined(t),δ(t)[r])"),
        ("expected", "guard(exp(t)<2,δ(bindD(d,g))[r])"),
        ("expected", "guard(exp(t)<2,guard(t≠0,δ(0)[r]))"),
        ("expected", "guard(exp(t)<2,δ(∑(i:ℕ). i)[r])"),
        ("expected", "guard(exp(t)<1/0,δ(0)[r])"),
        ("expected", "guard(exp(t,t)<2,δ(0)[r])"),
        ("expected", "guard(f(t)<2,δ(0)[r])"),
        ("expected", "guard(exp(t),δ(0)[r])"),
        ("expected", "guard(exp(t)<2,)"),
        ("expected", "guard(exp(t)<2,δ(0)[r],δ(1)[r])"),
        ("expected", "guard(exp(t)<2,δ(0)[r])·δ(1)"),
        ("qsym expectation", "guard(exp(t)<2,undefined(ℝ))"),
        ("expected", geom + "δ(3,)[r]"),
        ("expected", geom + "δ(i,i,)[r]"),
        ("expected", geom + "δ(,i)[r]"),
        ("expected", mixture.replace("[b≤1]", "[i≤1]")),
        ("expected", mixture.replace("[b≤1]", "[b≤i]")),
        ("expected", mixture.replace("(1/3)^b", "(1/3)^i")),
        ("expected", mixture.replace("(2/3)", "(1/3)")),
        ("expected", mixture.replace("1-b", "1-i")),
        ("expected", mixture.replace("δ(i+b,b)", "δ(i,i)")),
        ("expected", mixture.replace("b", "i")),
        ("expected", geom + "(" + fair_bit.replace("1/2", "1/0") + "δ(c·i)[r])"),
        ("expected", misses.replace("(i-k)", "(k-i)")),
        ("expected", misses.replace("j≤(i-k)", "j≤i")),
        ("expected", residuals.replace("((i-k)-j)", "(i-j)")),
        ("expected", residuals.replace("((i-k)-j)", "((i-k)-l)")),
        ("expected", trials.replace("k≤i", "k≤k")),
        ("expected", counted("i+k")),
        ("expected", counted("i+j")),
        ("expected", counted("i-1")),
        ("expected", counted("max(i-2,1)+1")),
        ("expected", counted("modZ(i-2,0)+1")),
        ("expected", counted("modZ(i-k,2)+1")),
        ("expected", counted("modZ(i-2-1,3)+1")),
        ("expected", counted("modZ(i,2·i)+1")),
        ("expected", counted("max(i-k,0)+1")),
        ("expected", counted("max(i-1-2,0)+1")),
        ("expected", counted("divN(i+1,0)+2")),
        ("expected", counted("divN(i+1,k)+2")),
        ("expected", counted("divN(i+1,2·i)+2")),
        ("expected", counted("divN(i+1,i+2·0)+2")),
        ("expected", counted("f(i)+1")),
        ("expected", counted("choose(i,k)·2")),
        ("expected", counted("choose(i,2,3)+1")),
        ("expected", counted("i+1").replace("^(i+1)·δ", "^i+1·δ")),
        ("expected", counted("i+1").replace("choose(i+1,k)", "choose(i,k)")),
        ("expected", trials.replace("i-k", "i-i")),
        ("expected", trials.replace("choose(i,k)", "choose(k,i)")),
        ("expected", trials.replace("δ(k)", "δ(i)")),
        ("expected", trials.replace("δ(k)", "δ([free=0]·3+[0<i]·k)")),
        ("expected", trials.replace("δ(k)", "δ([k<]·i)")),
        ("expected", trials.replace("δ(k)", "δ([f(k)=0]·k)")),
        ("expected", trials.replace("choose(i,k)·", "")),
        ("expected", fair.replace("(1/2)^i", "(1/2)^k")),
        ("expected", fair.replace("k≤i", "k≤j")),
        ("expected", visits.replace("(1/2)", "(2/2)")),
        ("expected", visits.replace("(1/3)", "(4/3)")),
        ("expected", visits.replace("(1/3)", "(1/0)")),
        ("expected", visits.replace("^j", "^i")),
        ("expected", visits.replace("j", "i")),
        ("expected", visits.replace("2/3·", "x·")),
        ("expected", visits.replace("δ(i,j)", "δ(1,j)")),
        ("expected", visits.replace("δ(i,j)", "δ(i,i)")),
        ("expected", visits.replace("δ(i,j)", "δ(i,j+k)")),
        ("expected", visits.replace("δ(i,j)", "δ((i,k),(j,i))")),
        ("expected", visits.replace("δ(i,j)", "δ((i,),())")),
        ("expected", visits.replace("δ(i,j)", "δ((i,j),)·δ(i,j)")),
        ("expected", visits.replace("δ(i,j)", "δ(i,f(j))")),
        ("expected", visits.replace("δ(i,j)", "δ(massD(d),i+j)")),
        ("expected", visits.replace("[r]", "[i]")),
        ("expected", visits.replace("[r]", "")),
        ("qsym success", visits.replace("δ(i,j)[r]", "δ(i,bindD(d,g))")),
        ("expected", visits.replace("[r]", "[x,x]")),
        ("expected", visits.replace("[r]", "[x,y,z]")),
        ("expected", visits[:-1]),
        ("expected", visits + "·δ(1)[x]"),
        ("expected", passage.replace("i^2", "k^2")),
        ("expected", passage.replace("k<3", "k<k")),
        ("expected", passage.replace("k", "i")),
        ("expected", passage.replace("i+3)!", "k+3)!")),
        ("expected", passage.replace("·choose", "·massD(d)·choose")),
        ("expected", passage.replace("i^2", "w(i)")),
        ("expected", passage.replace("[k<3]·", "")),
        ("expected", passage.replace("(i:ℕ)", "(r:ℕ)")),
        ("qsym expectation", "∑(k:ℕ). [k<3]·exp(3-k)+1"),
        ("qsym expectation", "2+∑(k:ℕ). [k<3]·exp(k)+1"),
        ("qsym expectation", "∑(k:ℕ). [k<k]·exp(k)"),
        ("qsym expectation", "∑(k:ℕ). exp(k)"),
        ("qsym expectation", "(∑(k:ℕ). [k<3]·exp(k))+k"),
        ("qsym expectation", "∑(k:ℕ). [k<3]·f(k)"),
        ("expected", split.replace("2≤n", "k≤n")),
        ("expected", split.replace("n sub 1", "n sub k")),
        ("expected", split.replace("n sub 1", "massD(d)")),
        ("expected", split + "+∑(j:ℕ). f(j)"),
        ("expected", split + "+[1<p]·massD(d)"),
        ("expected", split[:-1]),
        ("expected", f"∏(i<n). ({coin[1:-1]}·{interval})"),
        ("expected", f"∏(i<n). ({interval}·{coin[1:-1]})"),
        ("expected", f"∏(i<n). ({coin}·{interval}·δ(i)[x[i]])"),
        ("expected", f"∏(i<n). ({coin}+{interval})"),
        ("expected", f"∏(i<n). δ(i)[x[i]]·δ(i)[y[i]]"),
        ("expected", f"({joint})·(∏(j<m). (δ(1)[x[j]]))"),
        ("expected", f"({joint})·(∏(j<m). (δ(i)[z[j]]))"),
        ("expected", joint.replace("i<n", "i<x")),
        ("expected", joint.replace("i<n", "i<y")),
        ("expected", joint.replace("λ[y[i]]", "λ[y[j]]")),
        ("expected", joint.replace("0≤y", "x[i]≤y")),
        ("expected", joint.replace("0≤y", "x≤y")),
        ("expected", joint.replace("δ(0)", "δ(y)")),
        ("expected", joint.replace("δ(0)", "δ(y[i])")),
        ("expected", joint.replace("δ(0)", "δ(bindD(d,g))")),
        ("expected", joint.replace("2·i+3", "f(i)")),
        ("expected", joint.replace("2·i+3", "1/0")),
        ("expected", joint.replace("·[0", "·([0")),
        ("expected", joint + ")"),
        ("expected", joint[:-1]),
        ("expected", density.replace("[r[i]=1]", "[s[i]=1]")),
        ("expected", density.replace("[r[i]=1]", "[r[j]=1]")),
        ("expected", density.replace("[r[i]=1]", "[r[i]=1/0]")),
        ("expected", density.replace("[r[i]=1]", "[r[i]=f(i)]")),
        ("expected", density.replace("[r[i]=1]", "[r[i]=massD(d)]")),
        ("expected", density.replace("[r[i]=1]", "[r[i]=]")),
        ("expected", indexed.replace(":ℝ", ":Distribution(ℝ)")),
        ("expected", indexed.replace("s[j]-j", "s[j]-undefined(ℝ)")),
        ("expected", shared.replace("δ(r[i]₁)", "δ(r[i]₂)")),
        ("expected", shared.replace("δ(r[i]₁)", "δ(r[j]₁)")),
        ("expected", shared.replace("δ(r[i]₁)", "δ(r[i])")),
        ("expected", shared.replace("δ(r[i]₁)", "δ(f(r[i]₁))")),
        ("expected", shared.replace("λ[r[i]₁]", "λ[r[i]₂]")),
        ("expected", shared.replace("[r[i]₂]", "[s[i]₂]")),
        ("expected", shared.replace("[r[i]₂]", "[r[i]₁]")),
        ("expected", shared.replace("[r[i]₂]", "[r[i]₃]")),
        ("expected", shared[:-1] + "+δ(r[i]₁)[r[i]₁]·δ(0)[r[i]₂])"),
        ("expected", shared[:-1] + "+δ(1)[r[i]₁])"),
        ("expected", "∏(i<n). (δ(r[i])[r[i]])"),
        ("expected", "∏(i<n). (δ(i+guard(b,2))[r[i]])"),
        ("expected", "∏(i<n). (δ(i+f(i))[r[i]])"),
        ("expected", "∏(i<n). (δ(1/0)[r[i]])"),
        ("expected", "∏(i<n). (δ(i+2)[r[i]]+δ(i)[r[j]])"),
        ("expected", "∏(i<n). ((∫(x:ℝ). (δ(x,false)[r[i]])·([0≤x∧x≤1]·λ[x])))"),
        ("expected", f"{row}·{row}"),
        ("expected", f"{row}·{second[:-1]}"),
        ("expected", f"{row[1:]}·{second}"),
        ("expected", f"{row}·{scalar})"),
        ("expected", f"{row}·{scalar}·"),
        ("expected", f"{row}+{second}"),
        ("expected", f"{row}·(mystery(n))"),
        ("expected", f"{row}·(massD(d))·{second}"),
        ("expected", f"{row}·(∏(j<i). (δ(0)[s[j]]))"),
        ("expected", f"{row}·(∏(j<m). (f(j)·δ(0)[s[j]]))"),
        ("expected", f"{row}·(∏(j<m). (δ(0)[s[i]]))"),
        ("expected", f"{row}·([0≤p∧p≤1]·λ[q])"),
        ("expected", f"{row}·([0≤p∧p≤1]·1/0·λ[p])"),
        ("expected", f"{row}·(δ([f(j) for j in 0..n])[t])"),
        ("expected", f"{row}·(δ([j for j in 0..j])[t])"),
        ("qsym pmf", f"{row}·{second}"),
        ("qsym expectation", f"{row}·{second}"),
        ("expected", f"1/0·δ(0)[x]+1/2·{ramp}·λ[x]"),
        ("expected", f"(1/2)^x·δ(0)[x]+{ramp}·λ[x]"),
        ("expected", f"(1/2)^k·δ(0)[x]+{ramp}·λ[x]"),
        ("expected", f"f(n)·δ(0)[x]+{ramp}·λ[x]"),
        ("expected", f"1+2·δ(0)[x]+{ramp}·λ[x]"),
        ("expected", f"·δ(0)[x]+{ramp}·λ[x]"),
        ("expected", f"1/2·δ(0)[y]+1/2·{ramp}·λ[x]"),
        ("expected", f"1/2·δ(k)[x]+1/2·{ramp}·λ[x]"),
        ("expected", f"1/2·δ({ramp})[x]+1/2·{ramp}·λ[x]"),
        ("expected", f"1/2·δ(0)[x]+1/2·{ramp}·k·λ[x]"),
        ("expected", f"{bits}·b[i]·λ[x]"),
        ("expected", f"{bits}·i·λ[x]"),
        ("expected", f"{ramp}·k·λ[x]"),
        ("expected", f"k·{ramp}·λ[x]"),
        ("expected", f"{ramp}·(∑(j:ℕ). j)·λ[x]"),
        ("expected", f"if n=0 then {bits}·λ[y] else {bits}·λ[x]"),
        ("expected", f"if n=0 then f(n)·λ[x] else {bits}·λ[x]"),
        ("expected", f"if n=0 then δ({nested})[x] else 1·λ[x]"),
        ("expected", f"if {nested}=0 then δ(1)[x] else 1·λ[x]"),
        ("expected", "(∑(b:𝔹^(-1)). (∑(i:ℕ). [i<(-1)]·b[i]))·λ[x]"),
        ("expected", f"if n=0 then {bits}·λ[x] else {ramp}·i·λ[x]"),
        ("expected", f"{nested}·guard(k=0,n)·λ[x]"),
        ("expected", nested.replace("[j<k]", "[j<j]") + "·λ[x]"),
        ("expected", nested.replace("j", "k") + "·λ[x]"),
        ("expected", nested.replace("[j<k]·", "") + "·λ[x]"),
        ("expected", nested.replace("(x-j)^k", "(x-j)^k+1") + "·λ[x]"),
        ("expected", nested.replace("n+1", "f(n)") + "·λ[x]"),
        ("expected", ramp.replace("max(x-k,0)", "max(x-k,bindD(d,g))") + "·λ[x]"),
        ("expected", bits.replace("𝔹^n", "𝔹^b") + "·λ[x]"),
        ("expected", bits.replace("𝔹^n", "𝔹^m") + "·λ[x]"),
        ("expected", bits.replace("[i<n]", "[i≤n]") + "·λ[x]"),
        ("expected", bits.replace("[i<n]·", "") + "·λ[x]"),
        ("expected", bits.replace("[i<n]", "[i<f(n)]") + "·λ[x]"),
        ("expected", bits.replace("[i<n]", "[j<n]") + "·λ[x]"),
        ("expected", bits.replace("b[i]", "b[j]", 1) + "·λ[x]"),
        ("expected", bits.replace("b[i]", "b", 1) + "·λ[x]"),
        ("expected", bits.replace("b[i]", "y[i]", 1) + "·λ[x]"),
        ("expected", endpoints.replace("[1,2,3]", "[1,2]") + "·λ[x]"),
        ("expected", endpoints.replace("[1,2,3]", "[1,f(2),3]") + "·λ[x]"),
        ("expected", endpoints.replace("][i]", "][j]") + "·λ[x]"),
        ("expected", "if n=0 then 1/2·δ(0)[x]+1/2·δ(1)[y] else (∑(k:ℕ). [k<n]·max(x-k,0))·λ[x]"),
        ("expected", "if n=0 then 1/0·δ(0)[x] else (∑(k:ℕ). [k<n]·max(x-k,0))·λ[x]"),
        ("expected", "if n=0 then 1/2·δ(k)[x] else (∑(k:ℕ). [k<n]·max(x-k,0))·λ[x]"),
        ("expected", "(∑(k:ℕ). [k<k]·max(x-k,0))·λ[x]"),
        ("expected", "(∑(k:ℕ). [k<n]·max(x-k,0)+1)·λ[x]"),
        ("expected", "(∑(k:ℕ). [k<n]·f(k))·λ[x]"),
        ("expected", "(∑(k:ℕ). [k<n]·erf(x,k))·λ[x]"),
        ("expected", "(∑(k:ℕ). [k<n]·max(x-k,0))·λ[k]"),
        ("expected", "(∑(k:ℕ). [k<n]·max(x-k,0))·massD(d)·λ[x]"),
        ("expected", "∑(i:ℕ). (∏(i<i). (i+1)/2)·δ(i)[r]"),
        ("expected", "∑(i:ℕ). (∏(j<j). (j+1)/2)·δ(i)[r]"),
        ("expected", "∑(i:ℕ). (∏(0<i). 1/2)·δ(i)[r]"),
        ("expected", "∑(i:ℕ). (∏(j<i). f(j))·δ(i)[r]"),
        ("expected", "∑(i:ℕ). (∏(j<i). massD(d))·δ(i)[r]"),
        ("expected", "∑(i:ℕ). (∏(j<i). 1/2)·δ(∏(j<i). j)[r]"),
        ("expected", "∑(i:ℕ). (∏(j<i). 1/2·δ(i)[r]"),
        ("expected", "[∏(j<i). j]·∑(i:ℕ). (∏(j<i). 1/2)·δ(i)[r]"),
        ("expected", "∏(i<n). (1/2·δ(0)[r[i]]+1/2·δ(1)[r[j]])"),
        ("expected", "∏(i<n). ((1-i/n)·δ(0)[r[i]]+i/n·δ(1)[s[i]])"),
        ("expected", "∏(i<n). ((1-i/n)·δ(0)[r[i]]+f(i)·δ(1)[r[i]])"),
        ("expected", "∏(i<n). (1-i/n·δ(0)[r[i]]+i/n·δ(1)[r[i]])"),
        ("expected", "∏(i<n). (1/0·δ(0)[r[i]])"),
        ("expected", "∏(i<n). (i·δ(0)[i[i]])"),
        ("expected", "∏(i<n). (massD(d)·δ(0)[r[i]])"),
        ("qsym pmf", "[r.length=n]·∏(i<n). ((1-i/n)·[r[i]=0]+i/n·[r[j]=1])"),
        ("qsym pmf", "[s.length=n]·∏(i<n). ((1-i/n)·[r[i]=0]+i/n·[r[i]=1])"),
        ("qsym pmf", "[r.length=m]·∏(i<n). ((1-i/n)·[r[i]=0]+i/n·[r[i]=1])"),
        ("expected", "∏(i<n). ([i≤r[i]∧r[i]≤f(i)]·λ[r[i]])"),
        ("expected", "∏(i<n). (([i≤r[i]∧r[i]≤2·i+1]·(1/(i+1)))·λ[s[i]])"),
        ("expected", "∏(i<n). ((sqrt(2·π)⁻¹·exp(-1/2·r[j]^2))·λ[r[i]])"),
        ("expected", "∏(i<n). (exp(-abs(s[i]))·λ[r[i]])"),
        ("expected", "∏(i<n). (exp(-abs(r[i]))·λ[s[i]])"),
        ("expected", "∏(i<n). ([0≤r[i]]·exp(-f(r[i]))·λ[r[i]])"),
        ("expected", "∏(i<n). ([0≤r[j]]·exp(-r[i])·λ[r[i]])"),
        ("expected", "∏(i<n). ([0≤r[j]∧r[i]≤1]·λ[r[i]])"),
        ("expected", "∏(i<n). ([0≤r[i]∧s[i]≤1]·λ[r[i]])"),
        ("expected", "∏(i<n). ([0≤r[i]∧r[i]≤1]·λ[r[j]])"),
        ("expected", "∏(i<n). ([0≤r[i]∧r[i]≤1]·f(i)·λ[r[i]])"),
        ("expected", "∑(k:ℕ). choose(k,k)·(1/2)^n·δ(k)[r]"),
        ("expected", "∑(k:ℕ). choose(n,j)·(1/2)^n·δ(k)[r]"),
        ("expected", "∑(k:ℕ). choose(n,k)·f(k)·δ(k)[r]"),
        ("expected", "∑(k:ℕ). choose(n,k)·(1/2)^n·δ(f(k))[r]"),
        ("qsym pmf", "∑(k:ℕ). choose(n,k)·(1/2)^n+1·[r=k]"),
        ("expected", "∏(i<i). (δ(0)[r[i]])"),
        ("expected", "∏(i<n+divN(i,2)). (δ(0)[r[i]])"),
        ("expected", "∏(i<floorN(log(abs(i)+1)/2)). (δ(0)[r[i]])"),
        ("expected", "∏(i<floorN(n,2)). (δ(0)[r[i]])"),
        ("expected", "∑(k:ℕ). [k≤divN(n,k)]·w(k)·δ(k)[r]"),
        ("expected", "∑(k:ℕ). [k≤divN(n)]·w(k)·δ(k)[r]"),
        ("expected", "∑(k:ℕ). [k≤f(n)]·w(k)·δ(k)[r]"),
        ("expected", "∏(i<divN(n,2). (δ(0)[r[i]])"),
        ("expected", "∏(i<k+f(n)). (δ(0)[r[i]])"),
        ("expected", "∏(i<divN(n,2)). (δ(0)[r[j]])"),
        ("expected", "∏(i<n+guard(b,n)). (δ(0)[r[i]])"),
        ("expected", "δ(∑(j:ℕ). [j<n]·u(j))[r]"),
        ("expected", "(∏(i<2). (δ(0)+bindD(d,f)))[x,y]"),
        ("expected", "∏(i<n). δ(i)[r[j]]"),
        ("expected", "∏(i<n). δ(bindD(d,f))[r[i]]"),
        ("expected", "∏(i<n). δ(r[i])[r[i]]"),
        ("expected", "∏(i<n). δ(1)[r[i]]+δ(2)[r[i]]"),
        ("expected", "∏(i<n). f(i)"),
        ("expected", "∑(i:ℕ). f(i)·δ(2-0·i)[r]"),
        ("expected", "∑(i:ℕ). f(i)·δ(1/0+2·i)[r]"),
        ("expected", "∑(i:ℕ). f(i)·δ(-3/2+1/2·j)[r]"),
        ("expected", "∑(i:ℕ). f(i)·δ(i^2)[r]"),
        ("expected", "∑(i:ℕ). [i<logN(i,2)]·(1/2)^i·δ(i)[r]"),
        ("expected", "∑(i:ℕ). [i<logN(n)]·(1/2)^i·δ(i)[r]"),
        ("expected", "∑(i:ℕ). (2/2)^i·δ(i^2)[r]"),
        ("expected", "∑(i:ℕ). 1/3·(10/3)^i·δ(i^2)[r]"),
        ("expected", "∑(i:ℕ). (1/2)^j·δ(i^2)[r]"),
        ("expected", "∑(i:ℕ). (1/2)^i·δ(f(i))[r]"),
        ("expected", "∑(i:ℕ). (1/2)^i·δ(2^j)[r]"),
        ("qsym pmf", "∑(i:ℕ). (1/2)^i·[r=bindD(d,i)]"),
        ("expected", "∑(k:ℕ). [k≤k+1]·w(k)·δ(k^2)[r]"),
        ("expected", "∑(k:ℕ). [j≤n]·w(k)·δ(k^2)[r]"),
        ("expected", "[massD(d)>0]·" + finite + "δ(k)[r]"),
        ("expected", finite + "δ(3)[r]"),
        ("expected", "∑(k:ℕ). [k<40]·exp(-k)·(∑(k:ℕ). [k<40]·exp(-k))⁻¹·δ(k)[r]"),
        ("expected", "∑(k:ℕ). [k<40]·exp(-k)·(∑(j:ℕ). [j<k]·exp(-j))⁻¹·δ(k)[r]"),
        ("expected", "∑(k:ℕ). [k<40]·exp(-k)·(∑(j:ℕ). [j<40]·exp(-j))⁻¹·δ(j)[r]"),
        ("expected", "∑(k:ℕ). [k<40]·exp(-k)·(∑(j:ℕ). exp(-j))⁻¹·δ(k)[r]"),
        ("expected", "∑(k:ℕ). [k<40]·f(k)·(∑(j:ℕ). [j<40]·exp(-j))⁻¹·δ(k)[r]"),
        ("expected", finite + "(∑(j:ℕ). w(j))·δ(k)[r]"),
        ("expected", finite + "δ(∫(x:ℝ). f(k,x))[r]"),
        ("expected", finite + "δ(k+massD(d))[r]"),
        ("expected", finite + "[r=k]"),
        ("qsym pmf", "∑(k:ℕ). w(k)·[r=k]"),
        ("qsym pmf", finite + "[r=k+sumD(d)]"),
        ("expected", mean),
        ("qsym pmf", mean),
        ("qsym expectation", "⊥"),
        ("qsym expectation", "if b then ⊥ else ⊥"),
        ("qsym expectation", "if defined(n) then n else ⊥"),
        ("qsym expectation", "if b then massD(d) else ⊥"),
        ("qsym expectation", "if b then (∑(k:ℕ). w(k)) else ⊥"),
    ]
    def scans(items):
        names = []
        for i, (view, value) in enumerate(items):
            names.append(f"scan{i}.psi")
            case(names[-1], f"// {view}: {value}")
        return names
    report = run("--jobs=3", "--lean", root / "series", *scans(closed))
    assert f"Lean: {len(closed)} certified, 0 failed" in report, report
    case("scanProof.psi", "// qsym pmf: [r=1]\n// source only")
    report = run("--lean", root / "series", "scanProof.psi", status=1)
    assert "missing certified distribution" in report, report
    report = run("--jobs=3", *scans(rejected), status=1)
    assert report.count("residual operation") == len(rejected), report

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

    # Keep each exported query distinct, including equal file names, paths
    # with spaces and external programs. Diagnostics never request proofs.
    case("qsym/flags.psi", inline)
    external = root.parent / "flags.psi"
    external.write_text(inline, encoding="utf-8")
    paths = ["flags.psi", "qsym/flags.psi", "z with spaces.psi", "invalid.psi",
             "pending.psi", "skip.psi", "unknown.psi", external]
    proofs = root / "proof files"
    report = run("--lean=../proof files", "--jobs=3", "--structural", *paths, cwd=suite)
    assert "Checks: 10 passed, 0 failed" in report and "Lean: 9 certified, 0 failed" in report, report
    for name in ("flags.psi", "qsym/flags.psi"):
        proof = proofs / "test" / name / "expected.lean"
        assert str(suite / name) in proof.read_text(encoding="utf-8")
    assert len(list((proofs / "external").glob("*/flags.psi/expected.lean"))) == 1
    assert len(list(proofs.rglob("*.lean"))) == 9
    assert {p.name for p in (proofs / "test/z with spaces.psi").iterdir()} == {
        "expected.lean", "qsym-success.lean", "qsym-raw-error.lean",
        "qsym-error-mass.lean", "qsym-expectation.lean"}
    primary = root / "primary"
    report = run("--lean", primary, "--lean-primary", *paths)
    assert "Checks: 10 passed" in report and "Lean: 4 certified, 0 failed (primary" in report, report
    assert len(list(primary.rglob("*.lean"))) == 4
    empty = run("--lean", primary, "--lean-primary", "unknown.psi", "skip.psi", "pending.psi", status=1)
    assert "no result annotations selected" in empty, empty

    # A successful previous run cannot mask a failed or incomplete export.
    # Equally, proof generation cannot mask an ordinary output regression.
    case("retry.psi", inline)
    run("--lean", proofs, "retry.psi")
    saved = proofs / "test/retry.psi/expected.lean"
    saved.write_text("-- old proof", encoding="utf-8")
    for kind, message in [
            ("no proof", "did not write a Lean certificate"),
            ("translation only", "missing PSI source certificate"),
            ("source only", "missing certified distribution"),
            ("lean failed", "Lean rejected the proof"),
            ("result changed", "δ(7)[r]"),
            ("ordinary changed", "δ(9)[r]"),
            ("proof timeout", "timed out")]:
        case("retry.psi", inline + "// " + kind)
        report = run("--lean", proofs, "--timeout=1", "retry.psi", status=1)
        assert "Lean: 0 certified, 1 failed" in report and message in report, report
        assert list(saved.parent.iterdir()) == [saved]
        assert saved.read_text(encoding="utf-8") == "-- old proof"
    if os.name == "posix":
        import fcntl
        import time
        with (suite / "retry.lock").open() as lock:
            for attempt in range(100):
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    time.sleep(.01)
            else:
                raise AssertionError("a timed out Lean process survived")
    case("retry.psi", inline + "// qsym expectation: 1\n// qsym raw-error: 0\n// source only")
    report = run("--lean", proofs, "retry.psi", status=1)
    assert "missing certified expectation" in report and "missing certified error weight" in report, report
    assert "Lean: 0 certified, 3 failed" in report, report
    case("retry.psi", inline)
    run("--lean", proofs, "retry.psi")
    assert "sourceSound" in saved.read_text(encoding="utf-8")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(folder) / "checkout")
    print("PASS native test runner")
