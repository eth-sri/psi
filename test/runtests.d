// Compare native PSI expressions directly against annotations in the source.
// Run from the project root or from test/.
import core.thread : Thread;
import core.time : seconds, msecs;
import std.algorithm : canFind, max, sort, startsWith;
import std.conv : text, to;
import std.datetime.stopwatch : StopWatch;
import std.exception : enforce;
import std.file : SpanMode, dirEntries, exists, readText, thisExePath;
import std.getopt : getopt, defaultGetoptPrinter;
import std.path : absolutePath, buildNormalizedPath, dirSeparator, buildPath, dirName, relativePath;
import std.process : spawnProcess, tryWait, wait, kill, Config;
import std.regex : matchFirst, regex;
import std.stdio : File, stdin, stdout, stderr, writeln, writefln;
import std.string : indexOf, replace, split, splitLines, strip;
import std.typecons : Yes;

struct Check {
	string view;
	string value;
	size_t line;

	string[] flags() const {
		switch (view) {
			case "expected": return ["--raw"];
			case "qsym expected": return ["--outcomes"];
			case "qsym success": return ["--success"];
			case "qsym error-mass": return ["--error-mass"];
			case "qsym raw-error": return ["--raw-error"];
			case "qsym expectation": return ["--expectation", "--raw"];
			case "compilation error": return ["--error-json"];
			default: throw new Exception(text("line ", line, ": unknown view ", view));
		}
	}
}

struct Program {
	bool skip, pending;
	string[] args;
	Check[] checks;
	string[size_t] errors;
}

// Find the first line comment, ignoring // inside quoted paths and URLs.
// A second // on a commented-out return must not introduce a check.
ptrdiff_t lineComment(string line) {
	bool quoted;
	for (size_t i = 0; i < line.length; ++i) {
		if (quoted && line[i] == '\\') ++i;
		else if (line[i] == '"') quoted = !quoted;
		else if (!quoted && line[i .. $].startsWith("//")) return i;
	}
	return -1;
}

Program parse(string code, bool legacy) {
	Program program;
	bool header = true, compilationError;
	Check inlineResult;
	bool[string] seen;
	foreach (i, line; code.splitLines) {
		line = line.strip;
		if (!line.length) continue;
		auto start = lineComment(line);
		bool standalone = start == 0;
		auto comment = start < 0 ? "" : line[start + 2 .. $].strip;
		if (header && standalone) {
			if (comment.startsWith("-*-")) continue;
			if (comment.startsWith("skip")) {
				program.skip = true;
				return program;
			}
			if (comment.startsWith("compilation error")) {
				compilationError = true;
				continue;
			}
			if (comment.startsWith("args:")) {
				foreach (arg; comment["args:".length .. $].split) {
					// The old --dp backend no longer exists. Its examples
					// run on qsym with the same options as the other tests.
					if (arg != "--dp") program.args ~= arg;
				}
				continue;
			}
		}
		header = false;
		if (compilationError && (comment == "error" || comment.startsWith("error:"))) {
			program.errors[i+1] = comment == "error" ? "" : comment["error:".length .. $].strip;
		} else if (comment.startsWith("expected:")) {
			enforce(!inlineResult.line, text("line ", i+1, ": duplicate expected result"));
			inlineResult = Check("expected", comment["expected:".length .. $].strip, i+1);
		} else if (standalone && comment.startsWith("qsym ")) {
			auto colon = comment.indexOf(':');
			enforce(colon >= 0, text("line ", i+1, ": malformed qsym expectation"));
			auto check = Check(comment[0 .. colon], comment[colon+1 .. $].strip, i+1);
			check.flags(); // Validate the view before running any checks.
			enforce(check.value.length && check.view !in seen,
				text("line ", i+1, ": empty or duplicate ", check.view));
			seen[check.view] = true;
			program.checks ~= check;
		}
	}
	// An explicit collected law supersedes both the old inline syntax
	// and stale compilation-error headers on previously unsupported features.
	if ("qsym expected" !in seen) {
		if (compilationError)
			program.checks ~= Check("compilation error");
		else if (legacy || inlineResult.value.startsWith("TODO:"))
			program.pending = true; // Still run any verified projections.
		else if (inlineResult.line) {
			enforce(inlineResult.value.length, text("line ", inlineResult.line, ": empty expected result"));
			program.checks = inlineResult ~ program.checks;
		}
	}
	return program;
}

bool residual(string output) {
	// A locally finite series of Diracs on an arithmetic progression
	// specifies all the atoms. An unevaluated sum in a weight, moment or
	// normalizer still counts as a residual operation.
	output = output.strip;
	auto series = output.matchFirst(regex(
		`^∑\((i'*):ℕ\)\. [^∑δ]+·δ\((?:-?[0-9]+\+)?(?:[1-9][0-9]*·)?\1\)\[[^\[\]]+\]$`));
	if (!series.empty) output = output["∑".length .. $];
	// An explicit domain restriction on an input is a closed partial
	// result (e.g. a square observation at its critical value). Continue
	// to scan its body and reject unevaluated definedness queries.
	auto domain = output.matchFirst(regex(`^guard\([\p{L}_][\w']*≠0,`));
	if (!domain.empty && output[$-1]==')') output = output[domain.hit.length..$-1];
	// A program may return a function as its value. Accept its binder
	// only directly inside an atom, scanning the entire body as usual.
	if (output.startsWith("δ(λ(")) output = output["δ(λ".length..$];
	// λ[x] denotes Lebesgue measure, which is valid in a closed density.
	return !output.matchFirst(regex(`[∫∑∏⊥]|(?:λ|μ₀?|\b(?:fix|sumD|bindD|massD|maskedGraphD|defined|undefined|guard|seq|domain))\s*\(`)).empty;
}

struct Result {
	int status;
	string output, diagnostic;
}

File temporaryStream() {
	version (Posix) {
		// C tmpfile() can hard-code /tmp, ignoring a configured TMPDIR.
		import core.sys.posix.stdlib : mkstemp;
		import core.sys.posix.unistd : close, unlink;
		import std.exception : errnoEnforce;
		import std.file : tempDir;
		auto path = buildPath(tempDir(), "psi-runner-XXXXXX\0").dup;
		auto fd = mkstemp(path.ptr);
		errnoEnforce(fd != -1, "cannot create temporary stream");
		scope (failure) close(fd);
		errnoEnforce(unlink(path.ptr) == 0, "cannot unlink temporary stream");
		File file;
		file.fdopen(fd, "w+b");
		return file;
	} else return File.tmpfile();
}

string capture(File file, size_t limit) {
	file.rewind();
	return cast(string) file.rawRead(new char[limit]);
}

Result run(string root, string[] command, uint timeout, size_t expectedLength) {
	// Separate temporary streams avoid pipe deadlocks on large diagnostics.
	auto output = temporaryStream(), diagnostic = temporaryStream();
	auto timer = StopWatch(Yes.autoStart);
	auto pid = spawnProcess(command, stdin, output, diagnostic, null,
		Config.retainStdout | Config.retainStderr, root);
	scope (exit) wait(pid);
	while (true) {
		auto result = tryWait(pid);
		if (result.terminated)
			// Always read beyond the expected newline to detect extra output.
			return Result(result.status, capture(output, max(1024, expectedLength+2)),
				capture(diagnostic, expectedLength ? 4096 : 65536));
		if (timer.peek >= seconds(timeout)) {
			version (Posix) {
				import core.sys.posix.signal : SIGKILL;
				kill(pid, SIGKILL);
			} else kill(pid);
			throw new Exception(text("timed out after ", timeout, "s"));
		}
		Thread.sleep(2.msecs);
	}
}

// Check structured source locations so an unrelated parse error cannot
// satisfy a test for a later type error. A bare // error checks just the line.
void checkDiagnostics(Result result, string source, string[size_t] expected) {
	import std.json : parseJSON;
	enforce(result.status == 1 && !result.output.length && result.diagnostic.strip.startsWith("["),
		text("expected a source error, got exit ", result.status, " ", result.diagnostic));
	auto diagnostics = parseJSON(result.diagnostic).array;
	enforce(diagnostics.length, "expected a source error");
	bool marked = expected.length != 0;
	foreach (d; diagnostics) {
		enforce(d["source"].str == source && d["severity"].str == "error",
			text("unexpected diagnostic ", d));
		if (!marked) continue;
		auto line = d["start"]["line"].integer.to!size_t;
		auto message = d["message"].str;
		enforce(line in expected, text("unexpected error on line ", line, ": ", message));
		enforce(message.canFind(expected[line]),
			text("line ", line, ": expected ", expected[line], ", got ", message));
		expected.remove(line);
	}
	enforce(!expected.length, text("missing errors on lines ", expected.keys.sort));
}

enum Status { passed, skipped, pending, unspecified, failed }

struct Runner {
	string root, psi;
	uint timeout = 60;
	size_t checks, failures;

	Status test(string source, string label, bool legacy) {
		auto program = parse(readText(source), legacy);
		if (program.skip) return Status.skipped;
		if (!program.checks.length && !program.pending) return Status.unspecified;
		auto before = failures;
		foreach (check; program.checks) {
			++checks;
			try {
				auto result = run(root, [psi] ~ program.args ~ check.flags ~ source,
					timeout, check.value.length);
				if (check.view == "compilation error") {
					checkDiagnostics(result, source, program.errors);
				} else {
					enforce(result.status == 0 && !result.diagnostic.length,
						text("exit ", result.status, " ", result.diagnostic));
					enforce(result.output == check.value ~ "\n",
						text("expected ", check.value, "\\n, got ", result.output.replace("\n", "\\n")));
					enforce(!residual(result.output), "result still contains a residual operation");
				}
			} catch (Exception e) {
				++failures;
				stderr.writeln(label, check.line ? text(":", check.line) : "",
					" (", check.view, "): ", e.msg);
			}
		}
		if (failures != before) return Status.failed;
		return program.pending ? Status.pending : Status.passed;
	}
}

string normalized(string path) {
	return path.absolutePath.buildNormalizedPath;
}

int main(string[] args) {
	try {
		Runner runner;
		bool bad, todo;
		auto options = getopt(args,
			"bad", "Show only regressions", &bad,
			"todo", "Show regressions and programs awaiting expectations", &todo,
			"psi", "PSI executable", &runner.psi,
			"timeout", "Time limit per check in seconds (default 60)", &runner.timeout);
		if (options.helpWanted) {
			defaultGetoptPrinter("Usage: runtests [options] [FILE.psi ...]", options.options);
			return 0;
		}
		enforce(runner.timeout, "timeout must be positive");
		auto suite = normalized(exists(buildPath("test", "runtests.d")) ? "test" :
			exists("runtests.d") ? "." : dirName(thisExePath));
		runner.root = dirName(suite);
		runner.psi = runner.psi.length ? normalized(runner.psi) : buildPath(runner.root, "psi");
		bool[string] pending;
		foreach (line; readText(buildPath(suite, "legacy-expected.txt")).splitLines)
			if (line.length && line[0] != '#') pending[buildPath(suite, line)] = true;

		bool[string] selected;
		if (args.length == 1) {
			foreach (entry; dirEntries(suite, "*.psi", SpanMode.depth))
				if (entry.isFile) selected[entry.name] = true;
		} else {
			foreach (path; args[1 .. $])
				selected[normalized(exists(path) ? path : buildPath(suite, path))] = true;
		}
		auto sources = selected.keys;
		// Keep the original suite first, including for explicit selections.
		auto qsymDir = buildPath(suite, "qsym") ~ dirSeparator;
		bool qsym(string path) { return path.startsWith(qsymDir); }
		sources.sort!((a, b) => qsym(a) == qsym(b) ? a < b : !qsym(a));

		size_t[Status.max + 1] counts;
		foreach (source; sources) {
			auto label = relativePath(source, runner.root);
			Status status;
			auto timer = StopWatch(Yes.autoStart);
			try {
				status = runner.test(source, label, (source in pending) !is null);
			} catch (Exception e) {
				status = Status.failed;
				stderr.writeln(label, ": ", e.msg);
			}
			counts[status]++;
			if (bad && status != Status.failed) continue;
			if (todo && (status == Status.passed || status == Status.skipped)) continue;
			immutable names = ["passed", "skipped", "TODO (legacy result)", "unspecified", "failed"];
			writefln("%s %s (%dms)", names[status], label, timer.peek.total!"msecs");
			stdout.flush();
		}
		writeln("TOTAL: ", sources.length, "  passed: ", counts[Status.passed],
			"  skipped: ", counts[Status.skipped], "  regressions: ", counts[Status.failed],
			"  TODOs: ", counts[Status.pending], "  unspecified: ", counts[Status.unspecified]);
		writeln("Checks: ", runner.checks - runner.failures, " passed, ", runner.failures, " failed");
		return counts[Status.failed] ? 1 : 0;
	} catch (Exception e) {
		stderr.writeln("runtests: ", e.msg);
		return 2;
	}
}
