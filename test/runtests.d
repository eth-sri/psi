// Compare native PSI expressions directly against annotations in the source.
// Run from the project root or from test/.
import core.thread : Thread;
import core.time : seconds, msecs;
import std.algorithm : canFind, endsWith, max, min, sort, startsWith;
import std.conv : text, to;
import std.datetime.stopwatch : StopWatch;
import std.exception : enforce;
import std.file : SpanMode, dirEntries, exists, mkdir, mkdirRecurse, readText, rename, rmdirRecurse, thisExePath;
import std.getopt : getopt, defaultGetoptPrinter;
import std.path : absolutePath, baseName, buildNormalizedPath, dirSeparator, buildPath, dirName, relativePath;
import std.process : spawnProcess, tryWait, wait, kill, Config;
import std.regex : Regex, matchAll, matchFirst, regex, replaceAll;
import std.stdio : File, stdin, stdout, stderr, writeln, writefln;
import std.string : indexOf, replace, split, splitLines, strip;
import std.typecons : Yes;

struct Check {
	string view;
	string value;
	size_t line;
	bool undefinedResult;
	string[] parameters;

	string[] flags() const {
		switch (view) {
			case "expected": return ["--raw"];
			case "qsym expected": return ["--outcomes"];
			case "qsym success": return ["--success"];
			case "qsym error-mass": return ["--error-mass"];
			case "qsym raw-error": return ["--raw-error"];
			case "qsym expectation": return ["--expectation", "--raw"];
			case "qsym pmf": return ["--pmf", "--raw"];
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
		} else if (comment.startsWith("expected:") || comment.startsWith("expected undefined:")) {
			enforce(!inlineResult.line, text("line ", i+1, ": duplicate expected result"));
			bool missing = comment.startsWith("expected undefined:");
			auto value = comment[comment.indexOf(':')+1 .. $].strip;
			if (missing) {
				// Only a typed, top-level missing law can be requested. Never
				// let a nested undefined or a residual term bypass the scan.
				enforce(!value.matchFirst(regex(`^Distribution\((?:ℕ|ℤ|ℚ|ℝ|ℂ|𝔹|Unit)\)$`)).empty,
					text("line ", i+1, ": expected a scalar distribution type"));
				value = "undefined(" ~ value ~ ")";
			}
			inlineResult = Check("expected", value, i+1, missing);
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
	// In explicit infinite sums, distinguish free inputs of main from
	// summation variables that escaped their scope. Ignore annotations.
	if (code.canFind("∑(") && code.canFind("ℕ")) {
		auto source = code.replaceAll(regex(`//[^\n]*`), "");
		auto signature = source.matchFirst(regex(`^\s*def\s+main\s*\(([^()]*)\)`, "m"));
		if (!signature.empty) {
			auto natural = regex(`^\s*(` ~ ScalarReader.name ~ `)\s*:\s*ℕ\s*$`);
			foreach (field; signature[1].split(",")) {
				auto p = field.matchFirst(natural);
				if (!p.empty) foreach (ref check; program.checks) check.parameters ~= p[1];
			}
		}
	}
	return program;
}

// Consume c·q^i or q^(i+b). Compare digit strings so even very large
// rational probabilities can be checked without narrowing integers.
private auto geometricFactor(string input, string index) {
	return input.matchFirst(regex(
		`^(?:[1-9][0-9]*(?:/[1-9][0-9]*)?·)?\(([1-9][0-9]*)/([1-9][0-9]*)\)\^` ~
		`(?:` ~ index ~ `|\(` ~ index ~ `\+[0-9]+\))`));
}

private bool properRatio(string num, string den) {
	return num.length < den.length || (num.length == den.length && num < den);
}

// Recognize a single explicit enumeration of atoms. A finite support
// bound must be independent of the index. It can be implicit in the
// binomial coefficient. Infinite series can use a lattice or a summable
// geometric weight and an explicit map of the index.
bool atomSeries(string output, bool pmf, bool finiteOnly = false) {
	enum name = `[\p{L}_][\p{L}\p{N}_']*`;
	auto header = output.matchFirst(regex(`^(?:\[[^\[\]∑δ]+\]·)?∑\((` ~ name ~ `):ℕ\)\. `));
	if (header.empty) return false;
	auto index = header[1];
	auto point = pmf ? `\[` ~ name ~ `=([^\[\]∑δ]+)\]` :
		`δ\(([^∑δ\[\]]+)\)\[` ~ name ~ `\]`;
	auto row = header.post.matchFirst(regex(`^([^∑δ]+)·` ~ point ~ "$"));
	if (row.empty || row[2].canFind("∏")) return false;
	// A coefficient can contain a product over the indices before
	// this atom. Check the binder and every scalar factor.
	if (row[1].canFind("∏") && !scalarExpression(row[1], "", true, index)) return false;
	bool usesIndex(string expression) {
		foreach (token; expression.matchAll(regex(name)))
			if (token.hit == index) return true;
		return false;
	}
	auto bound = row[1].matchFirst(regex(`^\[(` ~ name ~ `)[<≤]([\p{L}\p{N}_'+·^(),/-]+)\](?:·|$)`));
	if (!bound.empty)
		return bound[1] == index && scalarExpression(bound[2],index) && usesIndex(row[2]);
	// Bounds can contain an indicator and a truncated natural difference.
	// Parse the entire bound with the index excluded, including inside
	// comparisons. The outer indicator must multiply the whole coefficient.
	if (row[1].startsWith("[" ~ index ~ "≤") || row[1].startsWith("[" ~ index ~ "<")) {
		auto start = 1 + index.length;
		start += row[1][start] == '<' ? 1 : "≤".length;
		auto scan = ScalarReader(row[1][start..$]);
		scan.excluded = index;
		scan.boundExpression = true;
		if (!scan.expression(0) || !scan.take("]") || !usesIndex(row[2])) return false;
		if (scan.input.length) {
			scan.excluded = "";
			if (!scan.take("·") || !scan.expression(0,true) || scan.input.length) return false;
		}
		return scalarExpression(row[2]);
	}
	if (finiteOnly) return false;
	// choose(n,k) has finite support in k. A coefficient buried inside
	// a sum, a denominator or a function does not bound the other terms.
	if (row[1].startsWith("choose(")) {
		auto choose = row[1].matchFirst(regex(`^choose\((.+?),` ~ index ~ `\)(?:·(.+))?$`));
		return !choose.empty && scalarExpression(choose[1],index) &&
			(!choose[2].length || scalarExpression(choose[2], "", true)) &&
			scalarExpression(row[2]) && usesIndex(row[2]);
	}
	// The weights c·q^i or q^(i+b) have finite total mass for 0<q<1.
	// The map need not be injective. Scan it as a scalar expression so
	// an arbitrary suspended computation inside a Dirac cannot pass.
	auto geometric = geometricFactor(row[1], index);
	if (!geometric.empty && !geometric.post.length)
		return properRatio(geometric[1], geometric[2]) && usesIndex(row[2]) && scalarExpression(row[2]);
	if (pmf) return false;
	enum denominator = `(?:/[1-9][0-9]*)?`;
	auto lattice = row[2].matchFirst(regex(`^(?:-?[0-9]+` ~ denominator ~ `[+-]|-)?` ~
		`(?:[1-9][0-9]*` ~ denominator ~ `·)?(` ~ name ~ `)$`));
	return !lattice.empty && lattice[1] == index;
}

// A length cannot use its own binder. A weight can depend on the
// current index, but sums in it must be parenthesized so that it is
// a factor of the atom. The certificate establishes definedness.
bool scalarExpression(string input, string excluded = "", bool factor = false,
		string productBound = "") {
	auto scan = ScalarReader(input);
	scan.excluded = excluded;
	scan.productBound = productBound;
	return scan.expression(0, factor) && !scan.input.length;
}

private struct ScalarReader {
	enum name = `[\p{L}_][\p{L}\p{N}_']*`;
	Regex!char token;
	string input, excluded, productBound;
	string[] parameters;
	bool boundExpression, closedSums;
	string axis;

	// Reserve binder names throughout a density to catch uses before
	// the binder or after its closing parenthesis. A name can be reused
	// in disjoint scopes, e.g. two independent sums over the same bits.
	struct Binder {
		string bound;
		bool bits, strict, used;
	}
	Binder[string] binders;

	this(string input) {
		this.input = input;
		token = regex(`^(?:[0-9]+|` ~ name ~ `)`);
	}

	bool take(string part) {
		if (!input.startsWith(part)) return false;
		input = input[part.length .. $];
		return true;
	}

	// Permit explicit finite scalar sums in moments and inside the
	// coefficients of factorial series. Reserve every index before parsing
	// bounds, including those of nested sums, to detect scope escapes.
	bool closedScalar(bool factor = false) {
		closedSums = true;
		foreach (header; input.matchAll(regex(`∑\((` ~ name ~ `):`))) {
			if (header[1] in binders || parameters.canFind(header[1])) return false;
			binders[header[1]] = Binder.init;
		}
		return expression(0, factor) && !input.length;
	}

	// A normalized finite measure can contain a second, closed scalar
	// sum in its weights. Check its scope independently of the row
	// index, then check the numerator and the location in that index.
	bool normalizedAtoms(bool pmf) {
		auto point = pmf ? `\[(` ~ name ~ `)=([^∑δ\[\]]+)\]` :
			`δ\(([^∑δ\[\]]+)\)\[(` ~ name ~ `)\]`;
		auto row = input.matchFirst(regex(`^∑\((` ~ name ~ `):ℕ\)\. \[(` ~ name ~ `)<([1-9][0-9]*)\]·([^∑δ]+)·(\(∑\((` ~ name ~ `):ℕ\)\. [^∑δ]+\)⁻¹)·` ~ point ~ "$"));
		if (row.empty || row[1] != row[2] || row[1] == row[6]) return false;
		auto axis = row[pmf ? 7 : 8];
		if (axis == row[1] || axis == row[6]) return false;
		if (!ScalarReader(row[5]).closedScalar(true)) return false;
		auto weight = ScalarReader(row[4]), value = ScalarReader(row[pmf ? 8 : 7]);
		weight.binders[row[1]] = Binder(row[3]);
		value.binders[row[1]] = Binder(row[3]);
		return weight.closedScalar(true) && weight.binders[row[1]].used &&
			value.closedScalar() && value.binders[row[1]].used;
	}

	// A scalar can start with parentheses, as in (i+j)·i. Only retry as
	// a tuple when the scalar parser fails inside the parentheses.
	bool atomFields(uint depth, out size_t fields) {
		if (depth >= 256) return false;
		do {
			auto start = input;
			if (!expression(depth)) {
				input = start;
				size_t nested;
				if (!take("(") || !atomFields(depth+1,nested) || !take(")")) return false;
			}
			++fields;
		} while (take(",") && !(fields == 1 && input.startsWith(")")));
		return true;
	}

	// Counted loops can use natural polynomials in parameters and
	// earlier results. Check range clipping and positive divisors here.
	// Outside a clip or signed remainder, only a known complement permits
	// subtraction. Compound exponents still require parentheses.
	bool trialCount(string[string] complements, uint depth, out bool compound, bool* positive = null) {
		if (depth >= 256) return false;
		// A product is positive if all factors are, and a sum if
		// any summand is. Unknown factors are still natural.
		bool sum, product = true;
		do {
			bool sub, factor;
			if (take("max(")) {
				if (!trialCount(complements, depth+1, sub) || !take("-") ||
					!trialCount(complements, depth+1, sub) || !take(",0)")) return false;
			} else if (input.startsWith("divN(") || input.startsWith("modZ(")) {
				bool remainder = take("modZ(");
				if (!remainder) take("divN(");
				if (!trialCount(complements, depth+1, sub)) return false;
				if (remainder && take("-") && !trialCount(complements, depth+1, sub)) return false;
				bool nonzero;
				if (!take(",") || !trialCount(complements, depth+1, sub, &nonzero) ||
					!nonzero || !take(")")) return false;
			} else if (take("choose(")) {
				if (!trialCount(complements, depth+1, sub) || !take(",") ||
					!trialCount(complements, depth+1, sub) || !take(")")) return false;
			} else if (input.startsWith("(")) {
				bool known;
				foreach (term, parent; complements) {
					if (!take(term)) continue;
					binders[parent].used = true;
					known = true;
					break;
				}
				if (!known && (!take("(") || !trialCount(complements, depth+1, sub, &factor) ||
					!take(")"))) return false;
			} else {
				auto id = input.matchFirst(token);
				if (id.empty) return false;
				input = id.post;
				factor = id.hit[0] >= '1' && id.hit[0] <= '9';
				if (auto b = id.hit in binders) b.used = true;
				else if (!parameters.canFind(id.hit) &&
					(id.hit[0] < '0' || id.hit[0] > '9')) return false;
			}
			product = product && factor;
			if (take("+")) {
				sum = sum || product;
				product = true;
			} else if (!take("·")) {
				if (positive) *positive = sum || product;
				return true;
			}
			compound = true;
		} while (true);
	}

	// A previous count used as the number of trials need not itself
	// occur in the final atom. Introduce the new index only afterwards.
	bool trialFactor(string index, ref string[string] complements) {
		import std.bigint : BigInt;
		if (!take("[" ~ index ~ "≤")) return false;
		auto start = input;
		bool compound;
		if (!trialCount(complements, 0, compound)) return false;
		auto bound = start[0 .. $-input.length];
		if (!take("]·")) return false;
		complements["(" ~ bound ~ "-" ~ index ~ ")"] = index;
		if (take("choose(" ~ bound ~ "," ~ index ~ ")·")) {
			if (take("(1/2)^" ~ (compound ? "(" ~ bound ~ ")" : bound))) return true;
		} else {
			if (bound != "1") return false;
			if (take("1/2")) return true;
		}
		auto rate = regex(`^\(([1-9][0-9]*)/([1-9][0-9]*)\)\^`);
		auto p = input.matchFirst(rate);
		if (p.empty || !properRatio(p[1],p[2])) return false;
		input = p.post;
		if (!take(index ~ "·")) return false;
		auto q = input.matchFirst(rate);
		if (q.empty || !properRatio(q[1],q[2])) return false;
		input = q.post;
		// Both fractions from the printer are reduced, hence complementary
		// probabilities have identical denominators.
		return take("(" ~ bound ~ "-" ~ index ~ ")") && p[2] == q[2] &&
			BigInt(p[1]) + BigInt(q[1]) == BigInt(p[2]);
	}

	// Several contractions may share one final atom. Check every local
	// weight, then parse all fields with exactly those indices in scope.
	// Reusing one index in several fields preserves their dependence.
	bool discreteAtoms(string[] inputs, bool success) {
		string[string] complements;
		parameters = inputs;
		closedSums = true;
		auto header = regex(`^∑\((` ~ name ~ `):ℕ\)\. `);
		do {
			auto h = input.matchFirst(header);
			if (h.empty || h[1] in binders || parameters.canFind(h[1])) return false;
			input = h.post;
			if (input.startsWith("[")) {
				if (!trialFactor(h[1], complements)) return false;
			} else {
				auto w = geometricFactor(input, h[1]);
				if (w.empty || !properRatio(w[1], w[2])) return false;
				input = w.post;
			}
			binders[h[1]] = Binder("ℕ");
			if (!take("·")) return false;
		} while (take("("));
		if (!take("δ(")) return false;
		size_t fields;
		if (!atomFields(0,fields) || !take(")")) return false;
		foreach (b; binders) if (!b.used) return false;
		// --success omits labels. The ordinary result may have a single
		// name or one name per outer field.
		if (!success) {
			if (!take("[")) return false;
			bool[string] labels;
			auto label = regex(`^` ~ name);
			do {
				auto axis = input.matchFirst(label);
				if (axis.empty || axis.hit in binders || axis.hit in labels) return false;
				labels[axis.hit] = true;
				input = axis.post;
			} while (take(","));
			if ((labels.length != 1 && labels.length != fields) || !take("]")) return false;
		}
		foreach (i; 1 .. binders.length) if (!take(")")) return false;
		return !input.length;
	}

	// The support can be a nonlinear scalar map. Recognize an explicit
	// factorial denominator in the outer index, and validate the complete
	// weight (including every inner bound) separately from the point.
	bool factorialAtoms() {
		auto row = input.matchFirst(regex(`^∑\((` ~ name ~ `):ℕ\)\. ([^δ]+)·δ\(([^δ∑]+)\)\[(` ~ name ~ `)\]$`));
		if (row.empty || row[1] == row[4]) return false;
		auto index = row[1];
		auto denominator = row[2].matchFirst(regex(`/\((` ~ name ~ `)\+[0-9]+\)!$`));
		if (denominator.empty || denominator[1] != index) return false;
		auto weight = ScalarReader(row[2]);
		weight.binders[index] = Binder("ℕ");
		if (!weight.closedScalar(true)) return false;
		auto point = ScalarReader(row[3]);
		point.binders[index] = Binder("ℕ");
		return point.closedScalar() && point.binders[index].used;
	}

	bool boundedIndex(string length) {
		if (!take("[")) return false;
		auto id = input.matchFirst(token);
		if (id.empty) return false;
		auto i = id.hit in binders;
		if (!i || !i.strict || i.bound != length) return false;
		i.used = true;
		input = id.post;
		return take("]");
	}

	bool finiteSum(uint depth) {
		auto id = input.matchFirst(token);
		if (id.empty) return false;
		auto binding = id.hit in binders;
		if (!binding || binding.bound.length) return false;
		input = id.post;
		bool bits = take(":𝔹^");
		bool strict;
		if (!bits) {
			if (!take(":ℕ). [" ~ id.hit)) return false;
			strict = take("<");
			if (!strict && !take("≤")) return false;
		}
		auto start = input;
		if (!expression(depth)) return false;
		auto bound = start[0..$-input.length];
		if (bits && !bound.matchFirst(regex(`^\(*-[0-9]+\)*$`)).empty) return false;
		if (!take(bits ? "). " : "]·")) return false;
		*binding = Binder(bound,bits,strict);
		scope(exit) *binding = Binder.init;
		// The support indicator must multiply the entire summand.
		// Parenthesized differences are fine, unguarded addends aren't.
		return expression(depth,true) && binding.used;
	}

	// In a product, only the current density coordinate and fields
	// already drawn in this cell can be read. A Dirac location may
	// depend on the latter, never on the value it defines.
	string coordinate;
	string[] previous;
	bool readsCurrent;

	bool cellReference() {
		if (take(coordinate)) {
			readsCurrent = true;
			return true;
		}
		foreach_reverse (x; previous)
			if (take(x)) return true;
		return false;
	}

	bool comparisons(uint depth) {
		do {
			if (!expression(depth) ||
				!(take("≤") || take("<") || take("=") || take("≠")) ||
				!expression(depth)) return false;
		} while (take("∧") || take("∨"));
		return true;
	}

	// A domain restriction may contain an elementary comparison such
	// as exp(t)<2. Check the whole condition with the scalar grammar,
	// then require a single nonempty result inside the outer guard.
	bool domainGuard() {
		if (!take("guard(") || !comparisons(0) || !take(",") ||
			input.length < 2 || input[$-1] != ')') return false;
		input = input[0..$-1];
		size_t depth;
		foreach (c; input) {
			if (c == '(' || c == '[') ++depth;
			else if (c == ')' || c == ']') {
				if (!depth) return false;
				--depth;
			} else if (c == ',' && !depth) return false;
		}
		return !depth;
	}

	bool expression(uint depth, bool factor = false) {
		if (depth >= 256) return false;
		do {
			take("-");
			// The printer drops parentheses around a final scalar sum.
			// Its body must consume the entire remaining expression.
			if (closedSums && !depth && !factor && take("∑("))
				return finiteSum(depth+1) && !input.length;
			// A closed atom or moment may distinguish empty ranges.
			// Check both operands under the current binder scope.
			if ((coordinate.length || boundExpression || (closedSums && !axis.length)) && take("[")) {
				if (!comparisons(depth+1) || !take("]")) return false;
			} else if (coordinate.length && cellReference()) {
				// The reference was consumed in its binding scope.
			} else if ((axis.length || closedSums) && take("(∑(")) {
				if (!finiteSum(depth+1) || !take(")")) return false;
			} else if (axis.length && take("[")) {
				if (!expression(depth+1)) return false;
				if (take("≤" ~ axis ~ "∧" ~ axis ~ "≤")) {
					if (!expression(depth+1) || !take("]")) return false;
				} else {
					// A literal list of interval widths uses the same
					// checked index as its bit vector.
					size_t count = 1;
					while (take(",")) {
						if (!expression(depth+1)) return false;
						++count;
					}
					if (!take("]") || !boundedIndex(text(count))) return false;
				}
			} else if (take("(")) {
				if (productBound.length && take("∏(")) {
					auto index = input.matchFirst(regex(`^[\p{L}_][\p{L}\p{N}_']*`));
					if (index.empty || index.hit == productBound) return false;
					input = index.post;
					if (!take("<" ~ productBound ~ "). ")) return false;
				}
				if (!expression(depth+1)) return false;
				if (coordinate.length && take(":") &&
					!(take("ℕ") || take("ℤ") || take("ℚ") || take("ℝ") || take("ℂ") || take("𝔹"))) return false;
				if (!take(")")) return false;
			} else {
				auto value = input.matchFirst(token);
				if (value.empty || value.hit == excluded) return false;
				input = value.post;
				if (auto b = value.hit in binders) {
					if (!b.bound.length || (b.bits && !boundedIndex(b.bound))) return false;
					b.used = true;
				} else if (take("(")) {
					// An application must be a known scalar operation of
					// the right arity. Check all arguments for the binder.
					switch (value.hit) {
					case "divN", "modZ", "logN", "choose", "min", "max":
						if (!expression(depth+1) || !take(",")) return false;
						break;
					case "floorN", "floor", "ceil", "abs", "sqrt", "log", "exp", "erf",
						"sin", "cos", "tan", "popcount":
						break;
					default:
						return false;
					}
					if (!expression(depth+1) || !take(")")) return false;
				} else if (closedSums && (value.hit[0] < '0' || value.hit[0] > '9') &&
					!parameters.canFind(value.hit)) return false;
			}
			if (axis.length || closedSums) take("!");
			take("⁻¹");
			if (input.startsWith("/0")) return false;
			if ((axis.length || coordinate.length) && input.startsWith("·λ[")) break;
			if (depth == 0 && factor && input.startsWith("·δ(")) break;
		} while (take("·") || take("/") || take("^") ||
			(!factor && (take("+") || take("-") || boundExpression && take(" sub "))));
		return true;
	}

	// Parse a sum of measures on a scalar cell or an ordered tuple of
	// fields. All summands must cover the same fields in the same order.
	bool cellMeasure(string row, bool fields, bool allowSum) {
		static string subscript(size_t j) {
			immutable string[10] digits = ["₀","₁","₂","₃","₄","₅","₆","₇","₈","₉"];
			return (j < 10 ? "" : subscript(j/10)) ~ digits[j%10];
		}
		size_t arity;
		do {
			previous = null;
			do {
				coordinate = row ~ (fields ? subscript(previous.length+1) : "");
				readsCurrent = false;
				if (!input.startsWith("δ(") && (!expression(0,true) || !take("·"))) return false;
				if (take("δ(")) {
					do {
						if (!expression(0)) return false;
					} while (take(","));
					if (!take(")") || readsCurrent) return false;
				} else if (!take("λ") || !readsCurrent) return false;
				if (!take("[" ~ coordinate ~ "]")) return false;
				previous ~= coordinate;
			} while (fields && take("·"));
			if (arity && previous.length != arity) return false;
			arity = previous.length;
		} while (allowSum && take("+"));
		return (!fields || arity > 1) && !input.length;
	}

	// Several independent cells may share a product index. Locate the
	// measure targets first, so neither a scalar multiplication nor a
	// tuple field can be mistaken for the start of a new factor.
	bool cellProduct(string index, string bound, bool bare, string[]* labels) {
		if (!bare) {
			if (!input.endsWith(")")) return false;
			input = input[0..$-1];
		}
		struct Cell {
			string label;
			bool fields;
			string rest;
		}
		Cell[] cells;
		auto target = regex(`(?:\)|λ)\[(` ~ name ~ `)\[(` ~ name ~ `)\]([₀-₉]*)\]`);
		foreach (m; input.matchAll(target)) {
			if (m[2] != index || m[1] == index) return false;
			if (!cells.length || m[1] != cells[$-1].label) {
				if (m[1] in binders) return false;
				// Reserve even later outputs while checking the first law.
				binders[m[1]] = Binder.init;
				cells ~= Cell(m[1],m[3].length != 0);
			}
			cells[$-1].rest = m.post;
		}
		if (!cells.length || (bare && cells.length != 1)) return false;
		foreach (id; bound.matchAll(regex(name)))
			if (id.hit in binders) return false;
		foreach (i, cell; cells) {
			if (i && !take("·")) return false;
			// A sum must be scoped to its own cell. An ungrouped sum
			// would leave some of the other outputs unbound.
			bool allowSum = !bare && cells.length == 1;
			input = input[0..$-cell.rest.length];
			while (cell.rest.startsWith(")")) {
				if (!take("(")) return false;
				cell.rest = cell.rest[1..$];
				allowSum = true;
			}
			if (!cellMeasure(cell.label ~ "[" ~ index ~ "]",cell.fields,allowSum)) return false;
			input = cell.rest;
			if (labels) *labels ~= cell.label;
		}
		return !input.length;
	}

	bool density() {
		auto measure = input.matchFirst(regex(`·λ\[(` ~ name ~ `)\]$`));
		if (measure.empty) return false;
		foreach (header; input.matchAll(regex(`∑\((` ~ name ~ `):`))) {
			if (header[1] == measure[1]) return false;
			binders[header[1]] = Binder.init;
		}
		// Check the whole output, including all branches for lengths
		// where there are too few draws to form a continuous density.
		while (take("if ")) {
			if (!expression(0) || !take("=") || !expression(0) || !take(" then ")) return false;
			if (!measureBranch(measure[1],true)) return false;
			if (!take(" else ")) return false;
		}
		return measureBranch(measure[1],false) && !input.length;
	}

	// A projection can contribute a point mass alongside a density at
	// any rank. Sum binders have no scope in the atomic components.
	bool measureBranch(string x, bool allowPureAtoms) {
		while (true) {
			if (!take("δ(")) {
				// A binomial mixture can leave a rank-dependent atom.
				// Parse the coefficient in the outer scope, before any
				// density or summation coordinates are available.
				auto weight = this;
				weight.excluded = x;
				if (!weight.expression(0,true) || !weight.take("·δ(")) break;
				input = weight.input;
			}
			if (!expression(0) || !take(")[" ~ x ~ "]")) return false;
			if (!take("+")) return allowPureAtoms;
		}
		// Only the continuous branch admits extra summation syntax.
		axis = x;
		scope(exit) axis = null;
		return expression(0) && take("·λ[" ~ x ~ "]");
	}
}

// Check that every factor uses the bound coordinate. The residual
// check still scans all scalar expressions.
bool atomProduct(string output, bool pmf, string[]* labels = null) {
	enum name = `[\p{L}_][\p{L}\p{N}_']*`;
	auto header = output.matchFirst(regex(`^(?:\(|\[[^\[\]∏]+\]·)?∏\((` ~ name ~ `)<([^.]+)\)\. `));
	if (header.empty || !scalarExpression(header[2],header[1])) return false;
	auto index = header[1];
	auto value = `-?[0-9]+(?:/[1-9][0-9]*)?`;
	auto axes = name ~ `(?:,` ~ name ~ `)*`;
	auto position = `\[` ~ index ~ `\]`;
	auto tuple = output.startsWith("(");
	auto rest = header.post;
	// A single point mass may be printed without parentheses. Parse
	// its payload and coordinate exactly as in a parenthesized cell,
	// keeping a sum outside the product out of its scope.
	auto bare = rest.startsWith("δ(") && !tuple && !pmf;
	if (!bare) {
		if (!rest.startsWith("(")) return false;
		rest = rest[1..$];
	}
	if (!tuple && !pmf)
		return ScalarReader(rest).cellProduct(index,header[2],bare,labels);
	auto atom = `δ\(` ~ value ~ `\)`;
	if (pmf) atom = `\[(` ~ name ~ `|\(` ~ axes ~ `\))` ~ position ~ "=" ~ value ~ `\]`;
	auto pattern = regex(atom);
	string axis;
	if (pmf) {
		auto length = output.matchFirst(regex(`^\[(` ~ name ~ `)\.length=([^\]]+)\]·`));
		if (!length.empty) {
			if (length[2] != header[2]) return false;
			axis = length[1];
		}
	}
	while (true) {
		auto term = rest.matchFirst(pattern);
		if (term.empty) return false;
		if (term.pre.length && (!term.pre.endsWith("·") ||
				!scalarExpression(term.pre[0..$-"·".length], "", true))) return false;
		if (pmf) {
			if (term[1] == index || (axis.length && axis != term[1])) return false;
			axis = term[1];
		}
		rest = term.post;
		if (!rest.startsWith("+")) break;
		rest = rest[1..$];
	}
	return tuple ? !rest.matchFirst(regex(`^\)\)\[` ~ axes ~ `\]$`)).empty : rest == ")";
}

// A joint law wraps each independent factor in its own parentheses.
// Split only at the outer boundary. Coefficients and exponents may
// themselves contain products of parenthesized scalar expressions.
private bool jointProduct(string output) {
	enum name = `[\p{L}_][\p{L}\p{N}_']*`;
	enum positive = `[1-9][0-9]*(?:/[1-9][0-9]*)?`;
	enum number = `(?:0|-?` ~ positive ~ `)`;
	auto interval = regex(`^\[` ~ number ~ `≤(` ~ name ~ `)∧(` ~ name ~ `)≤` ~ number ~
		`\]·(?:` ~ positive ~ `·)?λ\[(` ~ name ~ `)\]$`);
	auto point = regex(`^δ\(\[([^\[\]]+) for (` ~ name ~ `) in 0\.\.([^\[\]]+)\]\)\[(` ~ name ~ `)\]$`);
	auto header = regex(`^∏\((` ~ name ~ `)<`);
	bool[string] axes, indices;
	foreach (m; output.matchAll(regex(`∏\((` ~ name ~ `)<`))) indices[m[1]] = true;
	foreach (m; output.matchAll(regex(` for (` ~ name ~ `) in 0\.\.`))) indices[m[1]] = true;
	while (output.length) {
		if (output[0] != '(') return false;
		size_t end = 1, depth = 1;
		while (end < output.length && depth) {
			auto c = output[end++];
			if (c == '(') ++depth;
			else if (c == ')') --depth;
		}
		if (depth) return false;
		auto factor = output[1 .. end-1];
		output = output[end..$];
		if (output.length) {
			if (!output.startsWith("·(")) return false;
			output = output["·".length..$];
		}
		string[] labels;
		string index;
		if (factor.startsWith("∏(")) {
			auto x = factor.matchFirst(header);
			if (x.empty || !atomProduct(factor,false,&labels)) return false;
			index = x[1];
		} else if (factor.startsWith("δ(")) {
			auto x = factor.matchFirst(point);
			if (x.empty || x[2] == x[4] || !scalarExpression(x[1]) || !scalarExpression(x[3],x[2])) return false;
			labels ~= x[4];
			index = x[2];
		} else {
			auto x = factor.matchFirst(interval);
			if (x.empty || x[1] != x[2] || x[1] != x[3]) return false;
			labels ~= x[1];
		}
		foreach (label; labels) {
			if (label in axes) return false;
			axes[label] = true;
		}
		// Each index is local to its factor, even if siblings reuse it.
		foreach (id; factor.matchAll(regex(name)))
			if (id.hit in indices && id.hit != index && !labels.canFind(id.hit)) return false;
	}
	return axes.length >= 2;
}

// An explicitly bounded series may be one factor in a sum of guarded
// measures. Check each binder in its own scope. Leave the rest untouched
// so that residual operations in the other branches are still rejected.
private string checkedFactors(string s, bool pmf) {
	string result;
	while (true) {
		auto at = s.indexOf("(∑(");
		if (at < 0) return result ~ s;
		size_t end = at + 1;
		uint depth = 1;
		for (; end < s.length && depth; ++end) {
			if (s[end] == '(') ++depth;
			else if (s[end] == ')') --depth;
		}
		if (depth || !atomSeries(s[at+1 .. end-1],pmf,true)) return result ~ s;
		result ~= s[0..at+1] ~ s[at+1+"∑".length .. end];
		s = s[end..$];
	}
}

// A tuple of expectations has an independent summation scope per
// component. Split only at commas outside every nested expression.
private bool closedMean(string output, string[] parameters, uint depth = 0) {
	if (depth >= 256 || !output.length) return false;
	if (output[0] == '(' && output[$-1] == ')') {
		size_t start = 1, level;
		foreach (i, c; output[1..$-1]) {
			if (c == '(' || c == '[') ++level;
			else if (c == ')' || c == ']') {
				if (!level) break;
				--level;
			} else if (!level && c == ',') {
				if (!closedMean(output[start..i+1], parameters, depth+1)) return false;
				start = i+2;
			}
		}
		if (start > 1)
			return !level && (start == output.length-1 ||
				closedMean(output[start..$-1], parameters, depth+1));
	}
	auto reader = ScalarReader(output);
	reader.parameters = parameters;
	return reader.closedScalar();
}

bool residual(string output, string view, string[] parameters) {
	output = output.strip;
	auto product = output.indexOf("∏");
	if (product >= 0 && view == "expected" && output.startsWith("(") && jointProduct(output))
		output = output.replace("∏","");
	else if (product >= 0 && (view == "expected" || view == "qsym pmf") &&
		atomProduct(output,view == "qsym pmf"))
		output = output[0 .. product] ~ output[product + "∏".length .. $];
	auto sum = output.indexOf("∑");
	if (sum >= 0 && (view == "expected" || view == "qsym expected" ||
		view == "qsym success" || view == "qsym pmf") && atomSeries(output, view == "qsym pmf"))
		// Still scan the guard, bound, weight, atom and axis.
		output = output[0 .. sum] ~ output[sum + "∑".length .. $].replace("∏","");
	else if (sum >= 0 && (view == "expected" || view == "qsym expected" || view == "qsym success") &&
		ScalarReader(output).discreteAtoms(parameters,view == "qsym success"))
		output = output.replace("∑","");
	else if (sum >= 0 && (view == "expected" || view == "qsym pmf") &&
		ScalarReader(output).normalizedAtoms(view == "qsym pmf"))
		output = output.replace("∑","");
	else if (sum >= 0 && view == "qsym expectation" && closedMean(output, parameters))
		output = output.replace("∑","");
	else if (sum >= 0 && view == "expected" &&
			(ScalarReader(output).factorialAtoms() || ScalarReader(output).density()))
		output = output.replace("∑","");
	else if (sum >= 0 && (view == "expected" || view == "qsym expected" ||
		view == "qsym success" || view == "qsym pmf"))
		output = checkedFactors(output,view == "qsym pmf");
	// A conditional mean can be absent on the entire failure event.
	// Exact annotation matching has already checked the final branch.
	if (view == "qsym expectation" && !output.matchFirst(regex(`^if .+ then .+ else ⊥$`)).empty)
		output = output[0 .. $ - "⊥".length];
	// An explicit domain restriction on an input is a closed partial
	// result (e.g. a square observation at its critical value). Continue
	// to scan its body and reject unevaluated definedness queries.
	if (output.startsWith("guard(")) {
		auto domain = ScalarReader(output);
		if (!domain.domainGuard()) return true;
		output = domain.input;
	}
	// A program may return a function as its value. Accept its binder
	// only directly inside an atom, scanning the entire body as usual.
	if (output.startsWith("δ(λ(")) output = output["δ(λ".length..$];
	// λ[x] denotes Lebesgue measure, which is valid in a closed density.
	return !output.matchFirst(regex(`[∫∑∏⊥]|(?:λ|μ₀?|\b(?:fix|sumD|bindD|massD|maskedGraphD|derivR|defined|undefined|guard|seq|domain))\s*\(`)).empty;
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
	import std.utf : validate;
	file.rewind();
	// Read a byte past the limit to distinguish an exact fit from a
	// truncated diagnostic. Never split a UTF-8 code point in the report.
	auto data = cast(string) file.rawRead(new char[limit+1]);
	bool truncated = data.length > limit;
	if (truncated) {
		while (limit && (data[limit] & 0xC0) == 0x80) --limit;
		data = data[0 .. limit];
	}
	validate(data);
	return truncated ? data ~ "… [truncated]" : data;
}

Result run(string root, string[] command, uint timeout, size_t expectedLength) {
	// Separate temporary streams avoid pipe deadlocks on large diagnostics.
	auto output = temporaryStream(), diagnostic = temporaryStream();
	auto timer = StopWatch(Yes.autoStart);
	auto config = Config.retainStdout | Config.retainStderr;
	version (Posix) {
		// Put this invocation and any lake/lean descendants in a group
		// before exec. Each worker must be able to stop only its own job.
		import core.sys.posix.unistd : setpgid;
		config.preExecFunction = function () @trusted nothrow @nogc {
			return setpgid(0, 0) == 0;
		};
	}
	auto pid = spawnProcess(command, stdin, output, diagnostic, null, config, root);
	scope (exit) wait(pid);
	while (true) {
		auto result = tryWait(pid);
		if (result.terminated)
			// Always read beyond the expected newline to detect extra output.
			return Result(result.status, capture(output, max(1024, expectedLength+2)),
				capture(diagnostic, expectedLength ? 4096 : 65536));
		if (timer.peek >= seconds(timeout)) {
			version (Posix) {
				import core.sys.posix.signal : SIGKILL, stopGroup = kill;
				if (stopGroup(-pid.processID, SIGKILL) != 0) kill(pid, SIGKILL);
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

void checkResult(Result result, Check check) {
	enforce(result.status == 0 && !result.diagnostic.length,
		text("exit ", result.status, " ", result.diagnostic));
	enforce(result.output == check.value ~ "\n",
		text("expected ", check.value, "\\n, got ", result.output.replace("\n", "\\n")));
	enforce(check.undefinedResult || !residual(result.output, check.view, check.parameters), "result still contains a residual operation");
}

// PSI runs Lean before installing the file. Also check which claim was
// exported. sourceSound alone can certify an unevaluated presentation.
void checkCertificate(string path, Check check) {
	enforce(exists(path), "PSI did not write a Lean certificate");
	auto code = readText(path);
	bool checked(string theorem) {
		return code.canFind("\n#qsym_check_axioms " ~ theorem ~ "\n");
	}
	enforce(code.canFind("\nnamespace QSym.PSIProof\n") &&
		code.canFind("\nnoncomputable def source ") && checked("sourceSound"),
		"missing PSI source certificate");
	switch (check.view) {
		case "qsym expectation":
			enforce(checked("expected"), "missing certified expectation");
			break;
		case "qsym raw-error":
		case "qsym error-mass":
			// A joint law can establish the error weight together with
			// the successful returns, without a separate mass theorem.
			enforce(checked("reportedError") ||
				(checked("reported") && code.canFind("\nnoncomputable def errorProbability ")),
				"missing certified error weight");
			break;
		default:
			enforce(checked("reported"), "missing certified distribution");
	}
}

struct Report {
	Status status;
	size_t checks, failures, requested, certified;
	string[] messages;
	long elapsed;
}

struct Runner {
	string root, psi, lean;
	uint timeout = 60;
	bool valid, structural, primary;

	string proofPath(string source, string label, Check check) {
		// Never let a selected file outside the checkout escape the
		// proof directory. Distinguish external files with equal names.
		if (label.startsWith(".." ~ dirSeparator)) {
			import std.digest : toHexString;
			import std.digest.sha : sha256Of;
			label = buildPath("external", text(toHexString(sha256Of(source))), baseName(source));
		}
		return buildPath(lean, label, check.view.replace(" ", "-") ~ ".lean");
	}

	void certify(string[] command, string source, Check check, string path) {
		import std.uuid : randomUUID;
		mkdirRecurse(dirName(path));
		// A stale proof must never satisfy this run. Only publish the
		// new file once both Lean and the result checks have succeeded.
		auto stage = buildPath(dirName(path), text("Candidate_", randomUUID()));
		mkdir(stage);
		scope (exit) rmdirRecurse(stage); // Includes PSI's own temporary file on timeout.
		auto tmp = buildPath(stage, "Proof.lean");
		checkResult(run(root, command ~ ["--lean", tmp, source], timeout, check.value.length), check);
		checkCertificate(tmp, check);
		rename(tmp, path);
	}

	Status test(string source, string label, bool legacy, ref Report report) {
		auto program = parse(readText(source), legacy);
		if (program.skip || (valid && (program.pending ||
				(program.checks.length && program.checks[$-1].view == "compilation error")))) return Status.skipped;
		if (!program.checks.length && !program.pending) return Status.unspecified;
		foreach (check; program.checks) {
			++report.checks;
			bool proof = lean.length && check.view != "compilation error" &&
				(!primary || check.view == "expected" || check.view == "qsym expected");
			if (proof) ++report.requested;
			string path;
			try {
				auto command = (structural ? [psi,"--structural"] : [psi]) ~ program.args ~ check.flags;
				auto result = run(root, command ~ source, timeout, check.value.length);
				if (check.view == "compilation error") {
					checkDiagnostics(result, source, program.errors);
				} else {
					checkResult(result, check);
					if (proof) {
						path = proofPath(source, label, check);
						certify(command, source, check, path);
						++report.certified;
					}
				}
			} catch (Exception e) {
				++report.failures;
				report.messages ~= text(label, check.line ? text(":", check.line) : "",
					" (", check.view, path.length ? ", --lean " ~ path : "", "): ", e.msg);
			}
		}
		if (report.failures) return Status.failed;
		return program.pending ? Status.pending : Status.passed;
	}
}

// Workers never write to the terminal or share counters. In particular a
// slow first test cannot interleave its diagnostics with a later failure.
Report evaluate(Runner runner, string source, bool legacy) {
	Report report;
	auto label = relativePath(source, runner.root);
	auto timer = StopWatch(Yes.autoStart);
	try {
		report.status = runner.test(source, label, legacy, report);
	} catch (Exception e) {
		report.status = Status.failed;
		report.messages ~= text(label, ": ", e.msg);
	}
	report.elapsed = timer.peek.total!"msecs";
	return report;
}

bool interactive() {
	version (Posix) {
		import core.sys.posix.unistd : isatty;
		import std.process : environment;
		return isatty(stdout.fileno) && environment.get("TERM") != "dumb"
			&& !environment.get("EMACS").length && !environment.get("NO_COLOR").length;
	} else return false;
}

string normalized(string path) {
	return path.absolutePath.buildNormalizedPath;
}

int main(string[] args) {
	try {
		Runner runner;
		bool bad, todo, noColor;
		uint jobs = 1;
		string color = "auto";
		enforce(!args.canFind("--lean="), "--lean requires a directory");
		auto options = getopt(args,
			"bad", "Show only regressions", &bad,
			"todo", "Show regressions and programs awaiting expectations", &todo,
			"jobs|j", "Number of programs to test concurrently (default 1)", &jobs,
			"structural", "Run every check with --structural and the same expectations", &runner.structural,
			"lean", "Check and save a PSI source proof per result in DIR", &runner.lean,
			"lean-primary", "With --lean DIR, prove only the primary distribution per program", &runner.primary,
			"valid", "Skip compilation error tests and pending programs", &runner.valid,
			"color", "Color output (auto, always, never)", &color,
			"no-color", "Disable color and interactive progress", &noColor,
			"psi", "PSI executable", &runner.psi,
			"timeout", "Time limit per check in seconds (default 60)", &runner.timeout);
		if (options.helpWanted) {
			defaultGetoptPrinter("Usage: runtests [options] [FILE.psi ...]", options.options);
			return 0;
		}
		enforce(runner.timeout, "timeout must be positive");
		enforce(jobs, "jobs must be positive");
		enforce(runner.lean is null || (runner.lean.length && !runner.lean.startsWith("-")),
			"--lean requires a directory");
		enforce(!runner.primary || runner.lean.length, "--lean-primary requires --lean DIR");
		if (runner.lean.length) runner.lean = normalized(runner.lean);
		enforce(["auto", "always", "never"].canFind(color), "color must be auto, always or never");
		bool terminal = interactive() && !noColor && color != "never";
		bool colors = terminal || (!noColor && color == "always");
		string paint(string label, string code) {
			return colors ? "\033[" ~ code ~ "m" ~ label ~ "\033[0m" : label;
		}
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

		// As in Silq, submit the suite ahead of time and consume results
		// in source order. yieldForce waits without adding a worker.
		import std.parallelism : Task, TaskPool, task;
		auto timer = StopWatch(Yes.autoStart);
		auto pool = jobs > 1 && sources.length > 1
			? new TaskPool(min(jobs, sources.length).to!uint) : null;
		scope (exit) if (pool) pool.finish();
		Task!(evaluate, Runner, string, bool)*[] tasks;
		if (pool) {
			tasks.length = sources.length;
			foreach (i, source; sources) {
				tasks[i] = task!evaluate(runner, source, (source in pending) !is null);
				pool.put(tasks[i]);
			}
		}
		size_t[Status.max + 1] counts;
		size_t checks, failures, requested, certified;
		foreach (i, source; sources) {
			auto label = relativePath(source, runner.root);
			if (terminal) {
				stdout.write(paint("running", "1"), " ", label);
				stdout.flush();
			}
			auto report = pool ? tasks[i].yieldForce :
				evaluate(runner, source, (source in pending) !is null);
			if (terminal) {
				stdout.write("\r\033[0K");
				stdout.flush();
			}
			foreach (message; report.messages) stderr.writeln(message);
			auto status = report.status;
			counts[status]++;
			checks += report.checks;
			failures += report.failures;
			requested += report.requested;
			certified += report.certified;
			if (bad && status != Status.failed) continue;
			if (todo && (status == Status.passed || status == Status.skipped)) continue;
			immutable names = ["passed", "skipped", "TODO (legacy result)", "unspecified", "failed"];
			immutable codes = ["1;32", "36", "1;36", "33", "1;31"];
			writefln("%s %s (%dms)", paint(names[status], codes[status]), label, report.elapsed);
			stdout.flush();
		}
		writeln(paint("TOTAL:", "1"), " ", sources.length,
			"  ", paint("passed:", "1;32"), " ", counts[Status.passed],
			"  ", paint("skipped:", "36"), " ", counts[Status.skipped],
			"  ", paint("regressions:", "1;31"), " ", counts[Status.failed],
			"  ", paint("TODOs:", "1;36"), " ", counts[Status.pending],
			"  ", paint("unspecified:", "33"), " ", counts[Status.unspecified]);
		writeln("Checks: ", checks - failures, " passed, ", failures, " failed");
		if (runner.lean.length) {
			writeln("Lean: ", certified, " certified, ", requested - certified,
				" failed", runner.primary ? " (primary distributions only)" : "");
			if (!requested) {
				stderr.writeln("runtests: no result annotations selected for Lean certification");
				return 1;
			}
		}
		if (terminal) writefln("Total time: %.2fs", timer.peek.total!"msecs" / 1000.0);
		return counts[Status.failed] ? 1 : 0;
	} catch (Exception e) {
		stderr.writeln("runtests: ", e.msg);
		return 2;
	}
}
