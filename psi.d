// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module psi;

import std.array : split, join;
import std.exception : enforce;
import file=std.file;
import std.path : buildPath, dirName, extension;
import std.stdio : stderr, stdin, stdout, writeln;
import std.string : startsWith, strip;
import ast.declaration, ast.error, ast.expression, ast.lexer, ast.modules, ast.scope_, ast.summarize;
import astopt;
import qsym.binding : IntegrationLevel;
import qsymformats : Formats;
import qsymsimulate : simulate;
import qsym.functional : FunctionSyntax;
import qsym.ir : Session;
import qsym.simplify : Options, DensityMode;
import qsymtranslate : Translator;
import util.terminal : isATTy;

static this(){ astopt.importPath ~= buildPath(dirName(file.thisExePath),"library"); }

private struct Command{
	bool sourceProof, emitSource, presentation, outcomes, jsonErrors, dexpr, successOnly, errorOnly, stages;
	bool expectation, cdf, raw, rawError, noNormalize, pdf, pmf;
	ulong samples;
	IntegrationLevel integration;
	Formats formats;
	bool query() const { return expectation||cdf||raw||rawError||noNormalize||pdf||pmf; }
	string leanPath;
	string[] summarize, files;
}

private void checkClosed(ref FunctionSyntax syntax){
	if(syntax.scalar.variables.length)
		throw new Exception("unbound scalar in qsym translation: "~syntax.scalar.variables[0].name);
	if(syntax.functions.length)
		throw new Exception("unbound function in qsym translation: "~syntax.functions[0].name);
}

// A length field can be replaced with its opened witness by the checker.
// Hide generated binder names without guessing from a user variable's spelling.
private void nameResults(FunctionDef entry){
	import ast.type : isUnionWitness;
	import qsymshape : groupedRow;
	import ast.semantic_ : finalizeRetNames;
	if(!entry.body_) return;
	if(groupedRow(entry)){
		entry.retNames=["r"];
		finalizeRetNames(entry);
		return;
	}
	bool changed;
	foreach(e;entry.body_.subexpressions) if(auto id=cast(Identifier)e)
		if(id.meaning && isUnionWitness(id.meaning))
			foreach(ref name;entry.retNames) if(name==id.name){
				name="length";
				changed=true;
			}
	if(changed) finalizeRetNames(entry);
}

private void output(FunctionDef entry, string path, ref Command cmd, bool tryRows=true, string* candidate=null){
	enforce(!entry.params.length||!(cmd.successOnly||cmd.errorOnly),
		"--success and --error-mass require a nullary entry function");
	if(tryRows) nameResults(entry);
	if(!cmd.samples && !cmd.formats.active() && !cmd.cdf && !cmd.pdf &&
		!cmd.pmf && !cmd.emitSource && !cmd.stages && !cmd.presentation && !cmd.outcomes &&
		!astopt.noCheck && !astopt.trace && (!cmd.leanPath.length || cmd.sourceProof)){
		import qsymwalks : walkView;
		if(auto view=walkView(entry,cmd.raw,cmd.expectation,cmd.errorOnly || cmd.rawError,cmd.successOnly,cmd.leanPath)){
			writeln(view);
			return;
		}
		import qsymrestart : restartView;
		if(auto view=restartView(entry,cmd.raw,cmd.expectation,cmd.errorOnly || cmd.rawError,cmd.successOnly,cmd.leanPath)){
			writeln(view);
			return;
		}
		if(!cmd.expectation){
			import qsymfamilies : familyView;
			if(auto view=familyView(entry,cmd.raw,cmd.successOnly,cmd.errorOnly || cmd.rawError,cmd.leanPath)){
				writeln(view);
				return;
			}
		}
	}
	bool terminal=!cmd.leanPath.length && !cmd.errorOnly && !cmd.outcomes && !cmd.stages &&
		!cmd.successOnly && !cmd.presentation;
	bool applied=terminal || cmd.sourceProof && !cmd.presentation && !cmd.successOnly && !cmd.errorOnly;
	auto compiler=new Translator;
	compiler.preferRowLoops=tryRows && applied && !cmd.samples && !cmd.formats.active() &&
		!cmd.cdf && !astopt.trace;
	// Source certificates start at the whole law. Its unnormalized error
	// observation is the same projection as the standalone scalar query.
	import qsymshape : NeedNativeVector;
	string term;
	try term=compiler.translate(entry,cmd.successOnly,cmd.errorOnly && !cmd.sourceProof,cmd.stages);
	catch(NeedNativeVector ex){
		if(!tryRows) throw ex;
		return output(entry,path,cmd,false);
	}
	import qsymleansource : Source, leanSource;
	Source input;
	if(cmd.sourceProof) input=leanSource(entry,compiler.hasOutcomeMarkers,cmd.successOnly,cmd.presentation,compiler.keptRowLoop);
	auto session=Session.open();
	FunctionSyntax syntax;
	syntax.integration=cmd.integration;
	syntax.preserveInputOrder=true;
	if(cmd.emitSource){
		syntax.inspectType(session.arena,term);
		checkClosed(syntax);
		writeln(term);
		return;
	}
	import qsymarguments : applyArguments, checkArguments, namedSyntax;
	string[string] aliases;
	if(applied) term=applyArguments(syntax,term,entry,compiler,aliases);
	auto options=Options(DensityMode.preserve,cmd.leanPath.length!=0);
	auto result=syntax.run(session.arena,term,[],options);
	checkArguments(syntax,aliases);
	if(cmd.samples){
		simulate(entry,cmd.samples,cmd.expectation,cmd.cdf,cmd.raw,cmd.rawError,
			session.arena,result,compiler.hasOutcomeMarkers);
		return;
	}
	if(terminal && cmd.formats.active()){
		cmd.formats.aliases=aliases;
		writeln(cmd.formats.query(session.arena,syntax,result,entry,compiler.hasOutcomeMarkers,
			path,cmd.expectation,cmd.cdf,cmd.rawError,cmd.noNormalize,cmd.raw));
		return;
	}
	if(cmd.sourceProof || !cmd.leanPath.length && !cmd.errorOnly && !cmd.outcomes && !cmd.stages && !cmd.formats.active()){
		import qsymlean : structuralView;
		auto named=namedSyntax(syntax,aliases);
		// An opaque product continuation may have a stronger finite
		// observation. Keep the compact report if that trial fails.
		string tryFold(){
			string trial;
			output(entry,path,cmd,false,&trial);
			return trial;
		}
		auto view=structuralView(entry,compiler.hasOutcomeMarkers,cmd.successOnly,cmd.presentation,cmd.expectation,cmd.raw,cmd.rawError||cmd.errorOnly,
			session.arena,named,result,input,cmd.leanPath,cmd.pmf,cmd.cdf,cmd.noNormalize||cmd.errorOnly,
			compiler.keptRowLoop || candidate !is null,compiler.fill.name,compiler.keptRowLoop ? &tryFold : null);
		if(candidate !is null){ *candidate=view; return; }
		// If qsym could not observe the recursive row, retry the ordinary short
		// fold, including its own source embedding for proof export.
		if(compiler.keptRowLoop && !view) return output(entry,path,cmd,false);
		writeln(view);
		return;
	}
	if(cmd.leanPath.length) file.write(cmd.leanPath,syntax.exportCertificate(session.arena,result));
	if(cmd.formats.active()) writeln(cmd.formats.render(session.arena,syntax,result,path));
	else writeln(cmd.presentation?syntax.format(session.arena,result):syntax.formatOutcomes(session.arena,result));
	if(result.exhausted) stderr.writeln("simplification budget exhausted; showing the partial result");
}

private int run(string path, ref Command cmd){
	path=getActualPath(path);
	if(cmd.leanPath.length){
		import std.path : absolutePath, buildNormalizedPath;
		enforce(buildNormalizedPath(absolutePath(cmd.leanPath))!=buildNormalizedPath(absolutePath(path)),
			"--lean requires a different path from the PSI input");
	}
	auto previousImportPath=astopt.importPath;
	astopt.importPath=previousImportPath~dirName(path);
	scope(exit) astopt.importPath=previousImportPath;
	enforce(path.extension==".psi","unrecognized PSI source file: "~path);
	ErrorHandler err;
	if(cmd.jsonErrors) err=new JSONErrorHandler();
	else if(isATTy(stderr)) err=new FormattingErrorHandler();
	else err=new VerboseErrorHandler();
	scope(exit) err.finalize();
	TopScope sc;
	Expression[] exprs;
	if(auto code=importModule(path,err,exprs,sc,Location.init)) return code;
	if(err.nerrors) return 1;
	FunctionDef[] functions;
	FunctionDef entry;
	foreach(expr;exprs){
		if(auto fd=cast(FunctionDef)expr){
			functions~=fd;
			if(fd.name.name=="main") entry=fd;
		}else if(!cast(Declaration)expr&&!cast(DefineExp)expr&&!cast(CommaExp)expr&&!cast(ErrorExp)expr){
			err.error("top level expression must be a declaration",expr.loc);
		}
	}
	if(err.nerrors) return 1;
	if(cmd.summarize.length){
		foreach(fd;functions) writeln(getSummary(fd,cmd.summarize.dup).join(","));
		return 0;
	}
	auto entries=entry?[entry]:functions;
	enforce(entries.length!=0,"no function to translate in "~path);
	enforce(entries.length==1||!cmd.leanPath.length&&!cmd.successOnly&&!cmd.errorOnly&&!cmd.formats.casBench&&!cmd.formats.plot,
		"the requested export or outcome view requires a single entry point");
	foreach(fd;entries){
		try{
			if(entries.length>1) writeln(fd.name,":");
			output(fd,path,cmd);
		}catch(Exception e){ err.error(e.msg,fd.loc); }
	}
	return err.nerrors!=0;
}

int main(string[] args){
	try{
		Command cmd;
		for(size_t i=1;i<args.length;++i){
			auto arg=args[i];
			if(cmd.formats.parse(arg)) continue;
			switch(arg){
				case "--distributions":
					import qsymcatalog : distributionHelp;
					writeln(distributionHelp()); return 0;
				case "--noboundscheck": astopt.noBoundsCheck=true; break;
				case "--trace": astopt.trace=true; break;
				case "--kill": break; // Legacy compatibility switch, already inert in PSI.
				case "--nointegrate": cmd.integration=IntegrationLevel.none; break;
				case "--integratedeltas": cmd.integration=IntegrationLevel.deltas; break;
				case "--expectation": cmd.expectation=true; break;
				case "--pdf": cmd.pdf=true; break;
				case "--pmf": cmd.pmf=true; break;
				case "--cdf": cmd.cdf=true; break;
				case "--raw": cmd.raw=true; break;
				case "--raw-error": cmd.rawError=true; break;
				case "--nonormalize": cmd.noNormalize=true; break;
				case "--simulate": cmd.samples=1; break;
				case "--help","-h": import help : helpText; writeln(helpText); return 0;
				case "--syntax": import help : syntax; writeln(syntax); return 0;
				case "--emit-qsym","--qsym": cmd.emitSource=true; break;
				case "--error-json": cmd.jsonErrors=true; break;
				case "--nocheck": astopt.noCheck=true; break;
				case "--dexpr": cmd.dexpr=true; break;
				case "--stages": cmd.stages=true; break;
				case "--structural": break; // Retained for existing scripts.
				case "--presentation": cmd.presentation=true; break;
				case "--outcomes": cmd.outcomes=true; break;
				case "--success": cmd.successOnly=true; break;
				case "--error-mass": cmd.errorOnly=true; break;
				case "--lean","--lean-qsym":
					enforce(!cmd.leanPath.length,"choose one Lean export");
					cmd.sourceProof=arg=="--lean";
					enforce(++i<args.length && args[i].length,"expected a certificate path after "~arg);
					cmd.leanPath=args[i]; break;
				default:
					if(arg.startsWith("--simulate=")){
						import std.algorithm : all;
						import std.ascii : isDigit;
						import std.conv : to;
						auto count=arg["--simulate=".length..$];
						enforce(count.length&&count.all!isDigit,"expected --simulate=COUNT with a positive integer");
						cmd.samples=to!ulong(count);
						enforce(cmd.samples,"simulation count must be positive");
					}else if(arg.startsWith("--summarize=[")&&arg[$-1]==']'){
						cmd.summarize=arg["--summarize=[".length..$-1].split(",");
					}else{
						enforce(!arg.startsWith("-"),"unknown option: "~arg);
						cmd.files~=arg;
					}
			}
		}
		astopt.deferIntegration=cmd.integration!=IntegrationLevel.full;
		if(cmd.pmf)
			enforce(!cmd.pdf&&!cmd.cdf&&!cmd.expectation&&!cmd.rawError&&!cmd.samples&&!cmd.formats.active(),
				"--pmf requires a discrete PSI query without another result view or external format");
		enforce(!(cmd.rawError&&(cmd.raw||cmd.expectation)),"choose one of --raw-error and a result or expectation view");
		enforce(!(cmd.cdf&&cmd.expectation),"choose one of --cdf and --expectation");
		enforce(!cmd.formats.plotFile.length||cmd.files.length==1,"--plot-file requires a single PSI input");
		if(cmd.samples) enforce(!cmd.formats.active()&&!cmd.noNormalize&&!astopt.deferIntegration,
			"simulation requires normalized sampling without a symbolic output format");
		if(cmd.query()||cmd.samples)
			enforce(!cmd.dexpr&&!cmd.summarize.length&&!cmd.errorOnly&&!cmd.outcomes&&!cmd.stages&&!cmd.emitSource&&
				(!cmd.leanPath.length||cmd.sourceProof)&&!cmd.successOnly&&!cmd.presentation,
				"choose a PSI result query or a qsym translation view");
		if(cmd.sourceProof) enforce(!cmd.samples,
			"--lean requires a symbolic result");
		if(cmd.outcomes)
			enforce(!cmd.presentation&&!cmd.emitSource&&!cmd.dexpr&&!cmd.formats.active()&&!cmd.summarize.length,
				"--outcomes requires the collected qsym view");
		if(cmd.formats.active()) enforce(!cmd.emitSource&&!cmd.presentation&&!cmd.summarize.length,
			"external formats require a simplified result");
		enforce(!(cmd.successOnly&&cmd.errorOnly),"choose one of --success and --error-mass");
		if(cmd.successOnly||cmd.errorOnly)
			enforce(cmd.files.length==1&&!cmd.summarize.length,"outcome views need one PSI program");
		if(cmd.stages) enforce(!cmd.dexpr&&!cmd.summarize.length,"--stages requires PSI translation");
		if(cmd.sourceProof) enforce(!cmd.formats.active()&&!cmd.stages&&!cmd.outcomes&&!(cmd.errorOnly&&cmd.presentation)&&
			!astopt.noCheck&&!astopt.noBoundsCheck&&!astopt.trace,
			"--lean requires checked PSI and supports --presentation, --success and --error-mass. Use --lean-qsym for translation-only views.");
		if(cmd.dexpr){
			enforce(!cmd.files.length&&!cmd.leanPath.length&&!cmd.emitSource,"--dexpr reads qsym expressions from stdin");
			foreach(line;stdin.byLineCopy){
				auto source=line.strip;
				if(!source.length) continue;
				auto session=Session.open();
				FunctionSyntax syntax;
				syntax.integration=cmd.integration;
				auto result=syntax.run(session.arena,source);
				writeln(cmd.formats.active()?cmd.formats.render(session.arena,syntax,result):syntax.format(session.arena,result));
				stdout.flush();
			}
			return 0;
		}
		enforce(cmd.files.length,"no input files");
		enforce(!cmd.leanPath.length||cmd.files.length==1&&!cmd.emitSource&&!cmd.summarize.length,
			"--lean requires a single PSI input and simplified output");
		foreach(path;cmd.files) if(auto code=run(path,cmd)) return code;
		return 0;
	}catch(Exception e){
		stderr.writeln("error: ",e.msg);
		return 1;
	}
}
