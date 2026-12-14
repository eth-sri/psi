// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymlean;

import ast.declaration : FunctionDef;
import qsym.report : Report, terminalReport;
import qsym.functional : FunctionSyntax, FunctionResult;
import qsym.ir : Arena;
import qsym.readable : readableLean;
import qsymleansource : Source;
import std.conv : text;
import std.exception : enforce;
import std.string : startsWith;

// Named and raw views use the same observation, with or without proof export.
string structuralView(FunctionDef fd, bool checked, bool success, bool presentation, bool expectation,
                      bool raw, bool errorOnly, Arena arena, ref FunctionSyntax syntax, FunctionResult result,
                      Source input, string path) {
    import std.array : join;
    auto axis=fd.retNames.join(",");
    Report report;
    if(!presentation && !success && fd.getName=="main")
        report=terminalReport(arena,result,checked,axis);
    auto law=report.law;
    enforce(!expectation || report.meanTactic.length,
            "no certified conditional mean available for this --structural query");
    enforce(!errorOnly || law.literal.length,"no certified error probability available for this --structural query");
    auto shown=syntax.format(arena,result);
    if(law.literal.length) {

        bool fault=law.error.length && law.error!="0";
        if(errorOnly) shown=fault?law.error:"0";
        else if(expectation) {
            auto condition=fault?"|¬error":"";
            shown=(raw?"":"𝔼[" ~ axis ~ condition ~ "] = ") ~ law.mean;
        } else {
            import std.string : replace;
            shown=report.measure(axis);
            if(law.leanType=="Unit") shown=shown.replace("·δ()","").replace("δ()","1");
            else if(!report.indexed) {
                // Bool is the PSI scalar subtype {0,1}. Replace only inside
                // the arguments of a Dirac, never in an output identifier.
                shown=shown.replace("(true","(1").replace("(false","(0")
                    .replace(",true)",",1)").replace(",false)",",0)").replace(",true,",",1,").replace(",false,",",0,");
            }
            if(!raw) shown="p[" ~ axis ~ "] = " ~ shown;
        }
        if(!raw && !errorOnly && fault) shown~="\nPr[error] = " ~ law.error;
    }
    if(!path.length) return shown;
    auto certificate=syntax.exportCertificate(arena,result);
    auto endpoint=readableLean(arena,result);

    // Keep the semantic boundary and both readable endpoints before the
    // potentially long reconstruction of individual qsym reductions.
    enum header="import QSym\n";
    enforce(certificate.startsWith(header),"unrecognized qsym certificate header");
    string code=header ~ "\n/- Read source, answer and (when present) displayed together below.\n" ~
        "   The final theorems connect these definitions through the reduction trace. -/\n" ~ import("model/PSI.lean")[header.length..$];
    if(input.continuous) code~="\n" ~ import("model/PSIContinuous.lean");
    if(input.recursive) code~="\n" ~ import("model/PSIRecursion.lean");
    code~="\nnamespace QSym.PSIProof\nopen PSI\nopen scoped Distribution\n" ~
          "attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\nset_option linter.unusedVariables false\nset_option maxRecDepth 8192\n\n" ~
          "/- PSI source, with the checker's implicit conversions. -/\n" ~ input.declarations ~
          "\n/- The simplified qsym expression, before any terminal observation. -/\n" ~ endpoint.definition;
    if(law.literal.length)
        code~="\nnoncomputable def displayed : Option (Distribution.D " ~ law.leanType ~ ") :=\n  " ~ law.literal ~ "\n";
    if(law.literal.length && checked) code~="noncomputable def errorProbability : ℝ := " ~ law.error ~ "\n";
    if(expectation) code~="noncomputable def average : ℝ := " ~ law.mean ~ "\n";
    code~="\nend QSym.PSIProof\n\n/- qsym reduction steps -/\n" ~ certificate[header.length..$];
    auto args=" (γ : Binding.Globals) (ξ : Env) (ρ : Binding.Env [])";
    auto eval="(answer γ).evalDirect ξ ρ";
    code~="\nnamespace QSym.PSIProof\nopen PSI\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n" ~
          "attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\n" ~ endpoint.witness ~ "\n" ~
          "theorem translation" ~ args ~ " :\n    " ~ input.run ~ " = (BindingCertificate.t" ~
          text(result.reduction.input.id) ~ " γ).evalDirect ξ ρ := rfl\n\n" ~
          "theorem sourceSound" ~ args ~ " :\n    " ~ input.run ~ " = " ~ eval ~ " := by\n" ~
          "  rw [answer_eq]\n  exact (translation γ ξ ρ).trans ((BindingCertificate.reduction γ).soundDirect ξ ρ)\n" ~
          "#qsym_check_axioms sourceSound\n";
    if(law.literal.length) {
        code~="\ntheorem reported" ~ args ~ " :\n    ";
        if(law.mass=="0") {
            code~="Distribution.TotalEq source.run Distribution.zeroValue ∧\n" ~
                  "    displayed = Distribution.zeroValue ∧ errorProbability = 1 := by\n" ~
                  "  refine ⟨?_, rfl, rfl⟩\n  rw [sourceSound γ ξ ρ]\n  unfold answer\n  qsym_collect\n";
        } else {
            auto outLaw=checked?"(Distribution.withFailure displayed errorProbability)":"displayed";
            code~="Distribution." ~ report.relation ~ " source.run " ~ outLaw ~ " := by\n" ~
                  "  rw [sourceSound γ ξ ρ]\n  unfold answer displayed" ~ (checked?" errorProbability":"") ~
                  "\n  " ~ report.tactic ~ "\n";
        }
        code~="#qsym_check_axioms reported\n";
        if(report.relation=="BoundedEq")
            code~="\ntheorem conserved" ~ args ~ " : Distribution.massValue source.run = some 1 := by\n" ~
                  "  rw [(reported γ ξ ρ).mass]\n  unfold displayed\n" ~
                  "  apply Distribution.Gaussian.mass_one\n  norm_num\n#qsym_check_axioms conserved\n";
        if(expectation) {
            auto successLaw=checked?"(Distribution.bindValue source.run (some some))":"source.run";
            code~="\ntheorem expected" ~ args ~ " :\n    Distribution.ConditionalMean " ~
                  successLaw ~ " (" ~ law.score ~ ") average := by\n" ~
                  "  rw [sourceSound γ ξ ρ]\n  unfold answer average\n  " ~ report.meanTactic ~ "\n" ~
                  "#qsym_check_axioms expected\n";
        }
    }
    code~="end QSym.PSIProof\n";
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
        import std.string : splitLines;
        string message;
        foreach(line;check.output.splitLines)
            if(!line.startsWith("checked axioms for ")) message~=line ~ "\n";
        throw new Exception("Lean rejected the PSI source certificate. No certificate was written.\n" ~ message);
    }
    rename(tmp,destination);
}
