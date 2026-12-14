// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymlean;

import ast.declaration : FunctionDef;
import qsym.report : Report, queryReport, unnormalizedReport;
import qsym.functional : FunctionSyntax, FunctionResult;
import qsym.ir : Arena;
import qsym.observationproof : observationCertificate, SourceEmbedding;
import qsymleansource : Source;
import std.conv : text;
import std.exception : enforce;


// Named and raw views use the same observation, with or without proof export.
string structuralView(FunctionDef fd, bool checked, bool success, bool presentation, bool expectation,
                      bool raw, bool errorOnly, Arena arena, ref FunctionSyntax syntax, FunctionResult result,
                      Source input, string path, bool requireReport=false) {
    import std.array : join;
    auto axis=fd.retNames.join(",");
    Report report;
    if(!presentation && success)
        report=unnormalizedReport(arena,result);
    else if(!presentation && fd.getName=="main")
        report=queryReport(arena,result,checked,axis,expectation,errorOnly);
    auto law=report.law;
    auto available=law.literal.length || report.readings !is null;
    if(requireReport && (!available || expectation && !law.mean.length)) return null;
    enforce(!expectation || law.mean.length,
            "no certified conditional mean available for this --structural query");
    enforce(!errorOnly || available,"no certified error probability available for this --structural query");
    auto shown=available ? null : syntax.format(arena,result);
    if(success && law.literal.length) {
        auto view=result;
        if(report.probe !is null) view.reduction.output=report.probedTree;
        shown=syntax.formatOutcomes(arena,view);
    }
    else if(available) {
        bool fault=law.error.length && law.error!="0";
        if(errorOnly) shown=fault?law.error:"0";
        else if(expectation) {
            auto condition=fault?"|¬error":"";
            shown=(raw?"":"𝔼[" ~ axis ~ condition ~ "] = ") ~ law.mean;
        } else {
            if(law.coordinates.length) {
                import qsymresults : formatPoint;
                string[] points;
                foreach(atom;law.coordinates) {
                    auto value=formatPoint(arena,syntax,result,result.bindings.at(atom.value),fd.retNames);
                    if(!value.length) {
                        // Keep tuple axes grouped when the carrier does not
                        // have one component per syntactic return name.
                        points=[report.measure(axis,true)];
                        break;
                    }
                    if(!axis.length && atom.factor.length) points~=atom.factor[0..$-"·".length];
                    else points~=atom.factor ~ value;
                }
                shown=points.join("+");
            } else shown=report.measure(axis,true);
            if(!raw) shown="p[" ~ axis ~ "] = " ~ shown;
        }
        if(!raw && !errorOnly && fault) shown~="\nPr[error] = " ~ law.error;
    }
    if(!path.length) return shown;
    enum header="import QSym\n";
    string model=import("model/PSI.lean")[header.length..$];
    if(input.continuous) model~="\n" ~ import("model/PSIContinuous.lean");
    if(input.recursive) model~="\n" ~ import("model/PSIRecursion.lean");
    auto source=SourceEmbedding(model,"QSym.PSIProof","open PSI\n",input.declarations,input.run);
    if(input.countedLoop) {
        // Expose the original typed syntax to the counter proof. The change
        // below checks its identity with the certificate's input DAG.
        import qsym.readable : readableLean;
        source.declarations~="\n/- The unsimplified qsym term, including loop counters. -/\n" ~
            readableLean(arena,result,true).definition;
        source.translationProof="by\n  change _ = (original γ).evalDirect ξ ρ\n" ~
            "  unfold original\n  psi_repeat_translation";
    }
    auto code=observationCertificate(arena,syntax,result,report,expectation,source,checked && !success,success);
    checkAndWrite(path,code);
    return shown;
}

// Never replace a requested file with a failed proof. No PSI text is run as
// a command. The same file can be checked again with lake env lean.
private void checkAndWrite(string path,string code) {
    import std.file : exists, remove, rename, thisExePath, write;
    import std.path : absolutePath, buildPath, dirName;
    import std.process : environment, execute, Config;
    import std.uuid : randomUUID;
    auto destination=absolutePath(path);
    auto tmp=buildPath(dirName(destination), "PsiProof_" ~ text(randomUUID()) ~ ".lean");
    scope(exit) if(exists(tmp)) remove(tmp);
    write(tmp,code);
    auto root=buildPath(dirName(thisExePath),"qsym","lean");
    auto lake=environment.get("LEAN_PATH").length==0 && exists(buildPath(root,"lakefile.toml"));
    auto args=lake?["lake","env","lean",tmp]:["lean",tmp];
    import std.process : ProcessException;
    typeof(execute(args)) check;
    try check=execute(args,null,Config.none,size_t.max,lake?root:null);
    catch(ProcessException e)
        throw new Exception("cannot run " ~ args[0] ~ " for --lean. Build QSym in qsym/lean first. " ~ e.msg);
    if(check.status!=0) {
        import std.string : splitLines, startsWith;
        string message;
        foreach(line;check.output.splitLines)
            if(!line.startsWith("checked axioms for ")) message~=line ~ "\n";
        throw new Exception("Lean rejected the PSI source certificate. No certificate was written.\n" ~ message);
    }
    rename(tmp,destination);
}
