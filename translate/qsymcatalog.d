module qsymcatalog;

/// Show the checked prelude's actual measures, including their point masses.
string distributionHelp(){
	import qsymsample : parseSampleLiteral;
	import std.algorithm : findSplit, startsWith;
	import std.array : appender, join, replace;
	import std.format : formattedWrite;
	import std.string : splitLines, strip;

	auto result=appender!string;
	result.put("Supported primitive distributions\n");
	result.put("These are the sampling laws in the checked PSI prelude. Some may remain symbolic in qsym.\n");
	result.put("δ(v) is a point mass, λ is Lebesgue measure and [P] is an indicator.\n");
	result.put("The guards apply to the lowercase samplers. Use bernoulli(p) as an alias for flip(p).");

	void entry(string name,string args,string law,string guard){
		result.formattedWrite("\n\n%-32s ⇒   p[x|%s] = %s","x := "~name~"("~args~");",args,law);
		if(guard.length) result.put("\n                                     where "~guard);
	}

	// Primitive draws directly return a sampleFrom literal with output x.
	// Capitalized constructors wrap the same law in infer.
	string name,guard;
	foreach(line;import("prelude.psi").splitLines){
		auto s=line.strip;
		if(s.startsWith("def ")){
			name=s[4..$].findSplit("(")[0];
			guard=null;
		}else if(s.startsWith("assert(")){
			guard=s["assert(".length..$].findSplit(");")[0];
		}else if(s.startsWith(`return sampleFrom("(x;`)){
			auto law=parseSampleLiteral(s.findSplit(`"`)[2].findSplit(`"`)[0]);
			// These two assertions use an auxiliary sampleFrom to test a sum.
			if(name=="uniformInt") guard="⌈a⌉ ≤ ⌊b⌋";
			else if(name=="categorical") guard="p[i] ≥ 0 for every index i and ∑ p[i] = 1";
			// The literals bind the parameter λ as l to distinguish it from λ[x].
			else guard=guard.replace("λ","l").replace(">=","≥").replace("<=","≤");
			entry(name,law.parameters.join(","),law.body,guard);
		}
	}
	entry("dirac","e","δ(e)[x]",null);
	return result.data;
}
