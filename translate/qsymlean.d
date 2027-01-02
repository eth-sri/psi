// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymlean;

import ast.declaration : FunctionDef;
import qsymshape : compactProduct;
import qsym.report : Report, queryReport, successReport;
import qsym.functional : FunctionSyntax, FunctionResult;
import qsym.ir : Arena;
import qsym.observationproof : observationCertificate, SourceEmbedding;
import qsymleansource : Source;
import std.conv : text;
import std.exception : enforce;


// Named and raw views use the same observation, with or without proof export.
string structuralView(FunctionDef fd, bool checked, bool success, bool presentation, bool expectation,
                      bool raw, bool errorOnly, Arena arena, ref FunctionSyntax syntax, FunctionResult result,
                      Source input, string path, bool pmf, bool cdf, bool noNormalize, bool tryOnly=false,
                      string rowAxis=null, scope string delegate() tryFold=null) {
    import std.array : join;
    auto axis=rowAxis?rowAxis:fd.retNames.join(",");
    auto normalize = fd.getName=="main" && !noNormalize;
    import qsym.report : observeFinite;
    Report observe(ref FunctionResult candidate) {
        if(success) return successReport(arena,candidate);
        Report report;
        import ast.type : ArrayTy, VectorTy;
        import qsym.rowreport : rowReport;
        // Preserve the sized representation of a wide vector constructor
        // before the finite observer tries to materialize every entry.
        bool grouped=rowAxis && cast(VectorTy)fd.ret && fd.ret.isTupleTy &&
            fd.ret.isTupleTy.length>=compactProduct && !pmf && !cdf;
        if(grouped && !errorOnly) {
            import qsym.rowreport : pointRowReport;
            report=pointRowReport(arena,syntax,candidate,axis,checked,normalize);
        }
        if(!report.available && !errorOnly && (cast(ArrayTy)fd.ret || rowAxis && cast(VectorTy)fd.ret)) {
            auto rows=rowReport(arena,candidate,checked,normalize);
            if(!expectation || rows.meanFromLaw) report=rows;
        }
        if(!grouped && !report.available && !errorOnly && !pmf && !cdf &&
           (cast(ArrayTy)fd.ret || cast(VectorTy)fd.ret)) {
            import qsym.rowreport : pointRowReport;
            report=pointRowReport(arena,syntax,candidate,axis,checked,normalize);
        }
        if(!report.available)
            report=queryReport(arena,candidate,checked,axis,expectation,errorOnly,normalize,&syntax,checked,
                               cdf && fd.retNames.length == 1);
        if (!report.available && !expectation && !errorOnly && !pmf && !cdf) {
            import qsymshape : rowFields;
            import qsym.rowreport : rowTupleReport;
            bool[] fields;
            string[] labels;
            uint packs;
            if (rowFields(fd,packs,fields,labels)) {
                report = rowTupleReport(arena,&syntax,candidate,checked,normalize,packs,fields,labels);
                if (report.available) axis = labels.join(",");
            }
        }
        return report;
    }
    // Keep the ordinary fold ahead of speculative path expansion. In
    // particular, do not replace a working fold and its source witness
    // merely because we can now unroll the compact representation.
    auto report=presentation ? Report.init : observeFinite(result,&observe,tryFold is null);
    auto law=report.law;
    auto available=report.available;
    import qsym.projected : retryProjection;
    if (tryFold !is null && !expectation && !errorOnly && !pmf && !cdf && retryProjection(arena,result,report)) {
        auto image = tryFold();
        if (image.length) return image;
    }
    if(report.relation=="Factored" && (pmf || errorOnly || cdf || expectation)) {
        if(tryOnly) return null;
        report=Report.init;
        available=false;
    }
    bool failure=law.error.length && law.error!="0";
    if(tryOnly && rowAxis && failure) return null;
    string[] names;
    foreach(p;fd.params) names~=p.getName;
    auto given=names.length?"|"~names.join(","):"";
    string title(string value) {
        if(raw || errorOnly) return value;
        auto condition=given;
        if(expectation && failure && normalize) condition~=(given.length?",":"|")~"¬error";
        auto label=(expectation?"𝔼[":"p[") ~ axis ~ condition ~ "] = ";
        return label ~ value;
    }
    // Try a conservative completion only after existing observations.
    // The matcher never rewrites the old partial fixed point to a law.
    // Its proof checks the original and extended interpreters separately.
    import qsym.uniformpassage : Passage, passage;
    import qsym.passagereport : PassageReport;
    Passage crossing;
    if(!available && !checked && !presentation && !errorOnly && !pmf && !cdf &&
       !success && !fd.params.length && fd.retNames.length==1)
        crossing=passage(arena,result);
    import qsym.observationproof : ProjectedObservation;
    ProjectedObservation* projected;
    string shown;
    if(crossing.found) {
        auto solution=PassageReport(crossing);
        shown=title(expectation ? solution.expectation() : solution.distribution(axis));
    } else if(!available || expectation && !law.mean.length ||
       cdf && !law.coordinates.length && !report.pointView(axis,true).length) {
        if(tryOnly) return null;
        enforce(!pmf, "--pmf requires a discrete distribution with known point masses");
        // Never label a residual tagged kernel as a probability or return it
        // as an unlabelled normalized answer. Build the defining query in qsym.
        bool projection = expectation || errorOnly || cdf || raw && (checked || normalize);
        if(expectation && normalize && law.successMass=="0" && !path.length)
            shown=title("⊥");
        else if(projection) {
            import qsym.formatquery : Query, project, formatProjection;
            import qsym.ir : Term, Sort;
            Term x;
            auto slot = cast(uint)syntax.scalar.variables.length;
            if(cdf) {
                enforce(fd.retNames.length==1, "--cdf needs a scalar result");
                x=arena.variable(Sort.real_,cast(uint)syntax.scalar.variables.length);
                import qsym.spec : Parameter;
                syntax.scalar.variables~=Parameter(axis,Sort.real_);
            }
            auto kind = expectation?Query.mean:errorOnly?Query.error:cdf?Query.cdf:Query.measure;
            auto query=project(arena,result,checked,kind,normalize,x);
            if(path.length) projected = new ProjectedObservation(query,kind,slot);
            import qsym.cumulative : simplifyCDF;
            auto compact=kind==Query.cdf ? simplifyCDF(arena,syntax,query,slot).display : null;
            shown=title(compact.length ? compact :
                kind==Query.measure ? (checked ? syntax.formatCheckedQuery(arena,query) : syntax.format(arena,query)) :
                formatProjection(arena,syntax,query));
        } else if(presentation || success || raw) shown=syntax.format(arena,result);
        else if(!checked && fd.retNames.length==1) {
            shown="unnormalized outcomes[" ~ axis ~ given ~ "] = " ~ syntax.formatAt(arena,result,axis);
        } else {
            // An error marker has type Distribution(T), even when the PSI
            // return value has type T. Keep its whole law, and likewise for
            // a product or unit without a single name for the carrier.
            auto args=names.length ? "(" ~ names.join(",") ~ ")" : "";
            shown="unnormalized outcomes" ~ args ~ " = " ~ syntax.format(arena,result);
        }
    } else if(success && law.literal.length) {
        auto view=result;
        import qsym.binding : BoundTerm;
        if(report.probedTree != BoundTerm.init) view.reduction.output=report.probedTree;
        if (report.successView.length) shown=report.successView;
        else if (law.density.length && report.relation == "BoundedEq") {
            auto variable = axis.length ? axis : "x";
            shown="Λ(" ~ variable ~ ":ℝ). " ~ report.measure(variable,true);
        } else if (report.relation=="TotalEq" && law.atoms.length && law.leanType=="Bool") {
            // Boolean atoms are unambiguous. Numeric atoms still need the
            // type annotations supplied by formatOutcomes.
            shown=report.measure("");
        } else shown=syntax.formatOutcomes(arena,view);
    }
    else if(report.relation=="Factored") {
        auto d=report.measure(axis);
        auto successful="bindD(d,λ(x). x)";
        shown=title("let d="~d~" in "~(normalize ? "normalizeAgainst(d,"~successful~")" : successful));
    }
    else if(available) {
        if(errorOnly) shown=failure?law.error:"0";
        else if(expectation) shown=title(raw ? law.mean : report.conditionalMean(arena,syntax,result));
        else {
            if(law.coordinates.length) {
                import qsymresults : formatPoint;
                string[] points;
                foreach(atom;law.coordinates) {
                    auto value=formatPoint(arena,syntax,result,result.bindings.at(atom.value),fd,pmf,cdf);
                    if(!value.length) {
                        // Keep tuple axes grouped when the carrier does not
                        // have one component per syntactic return name.
                        points=[pmf||cdf ? report.pointView(axis,cdf) : report.measure(axis,true)];
                        break;
                    }
                    if(!axis.length && atom.factor.length) points~=atom.factor[0..$-"·".length];
                    else if(!raw && !pmf && !cdf && report.guarded !is null && fd.retNames.length==1)
                        points~="(" ~ law.successMass ~ ")·" ~ value;
                    else points~=atom.factor ~ value;
                }
                shown=points.join("+");
                import qsym.product : factoredProduct;
                if (law.coordinates.length >= compactProduct) if (auto compact=factoredProduct(arena,result,checked,normalize,fd.retNames,pmf,cdf))
                    if(compact.length < shown.length) shown=compact;
            } else shown=pmf||cdf ? report.pointView(axis,cdf) : report.measure(axis,true,!raw);
            enforce(shown.length,cdf?"no cumulative distribution available":
                "--pmf requires a discrete distribution with known point masses");
            shown=title(shown);
        }
        if(!raw && !errorOnly && failure) shown~="\nPr[error" ~ given ~ "] = " ~ law.error;
    }
    if(!path.length) return shown;
    enum header="import QSym\n";
    string model=import("model/PSI.lean")[header.length..$];
    if(input.jointObservation) model~="\n" ~ import("model/PSIJoint.lean");
    if(input.continuous) model~="\n" ~ import("model/PSIContinuous.lean");
    if(input.locationValues) model~="\n" ~ import("model/PSILocationValue.lean");
    if(input.strictScore) model~="\n" ~ import("model/PSIStrictObservation.lean");
    if(input.uniformGuards) model~="\n" ~ import("model/PSIUniformComparison.lean");
    if(input.unions) model~="\n" ~ import("model/PSIUnion.lean");
    if(input.recordPaths) model~="\n" ~ import("model/PSIPaths.lean");
    if(input.recordHeights) model~="\n" ~ import("model/PSITraversal.lean");
    if(input.recordHeights && !checked) model~="\n" ~ import("model/PSIRealTraversal.lean");
    if(input.locations) model~="\n" ~ import("model/PSILocation.lean");
    if(input.tupleRows) model~="\n" ~ import("model/PSITupleRow.lean");
    if(input.slices) model~="\n" ~ import("model/PSISlice.lean");
    if(input.literalSlice) model~="\n" ~ import("model/PSILiteralSlice.lean");
    if(input.literals) model~="\n" ~ import("model/PSILiteral.lean");
    if(input.recursive) model~="\n" ~ import("model/PSIRecursion.lean");
    if(input.repeatConversion) {
        if(!input.naturalCounter) model~="\n" ~ import("model/PSIStaticRepeat.lean");
    }
    else if(input.countedLoop || input.ranges) model~="\n" ~ import("model/PSIRepeat.lean");
    if(input.retry) model~="\n" ~ import("model/PSIRetry.lean");
    if(input.rankProofs.length) model~="\n" ~ import("model/PSIRanked.lean");
    if(input.bitwise) model~="\n" ~ import("model/PSIBits.lean");
    if(input.ranges || input.rowSplits || input.fixedComprehensions) model~="\n" ~ import("model/PSIIterator.lean");
    if(input.ranges) model~="\n" ~ import("model/PSIRange.lean");
    if(input.ranges && input.computedRange) model~="\n" ~ import("model/PSIComputedRange.lean");
    if(input.rowSplits) model~="\n" ~ import("model/PSIRowSegment.lean");
    if(input.rowSplits && input.ranges) model~="\n" ~ import("model/PSIRowSplit.lean");
    if(crossing.found) {
        import qsymleansource : leanSource;
        auto family=leanSource(fd,false,false,false,false,true);
        auto code=header ~ model ~ "\n" ~ import("model/PSIIntegrated.lean") ~
            "\nnamespace QSym.PSIProof\nopen PSI\nopen scoped Distribution\n" ~
            "attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\n" ~
            "set_option linter.unusedVariables false\nset_option maxRecDepth 8192\n" ~
            "namespace Original\n" ~ input.declarations ~ "\nend Original\n" ~
            family.declarations ~ PassageReport(crossing).certificate(normalize);
        checkAndWrite(path,code);
        return shown;
    }
    auto source=SourceEmbedding(model,"QSym.PSIProof","open PSI\n",input.declarations,input.run);
    if(input.rankProofs.length) source.translationProof="by\n  first\n  | rfl\n" ~ input.rankProofs.join("\n");
    else if(input.queryVisits) {
        source.model~="\n" ~ import("model/PSIVisits.lean");
        source.translationProof="by\n  repeat\n    psi_visit_step\n    · rfl\n    intro d\n  rfl";
    }
    // Avoid unfolding one fixed point while comparing the next one.
    // This selects a translation proof, independently of the cell laws.
    bool rowKernel = input.recursive && (report.composition !is null && report.composition.cells.length ||
        report.rowLength == "0" && !report.leanMean.length);
    if(rowKernel) source.model~="\n" ~ import("model/PSIApplication.lean") ~ "\n" ~ import("model/PSIRowApplication.lean");
    if(input.repeatConversion) source.translationProof=input.repeatConversion;
    else if(input.countedLoop || input.ranges || input.wideInteger || input.signedPower || input.promotedProjection || input.promotedState || rowKernel) {
        // Expose the original typed syntax to the translation proof. The change
        // below checks its identity with the certificate's input DAG.
        import qsym.readable : readableLean;
        auto detail=rowKernel ? "indexed applications" : input.countedLoop || input.ranges ? "loop counters" :
            input.promotedState ? (input.promotedField?"widened loop state":"integer loop state") : input.wideInteger ? "integer literals" : input.promotedProjection ? "widened projections" : "signed powers";
        source.declarations~="\n/- The unsimplified qsym term, including " ~ detail ~ ". -/\n" ~
            readableLean(arena,result,true).definition;
        auto rangeProof=input.computedRange ? "psi_computed_range_translation source" : "psi_range_translation source";
        auto prove=input.ranges && input.rowSplits ?
            "simp only [" ~ (["source"] ~ input.stateHelpers).join(", ") ~ "]\n  psi_split_range_translation" :
            input.ranges && input.locations ?
            "psi_open_locations source\n  " ~ rangeProof :
            input.ranges ? rangeProof :
            input.countedLoop ? "psi_repeat_translation source" :
            rowKernel ?
            "simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons,\n" ~
            "    Distribution.Convolution.eval_mul, Distribution.Convolution.eval_add,\n" ~
            "    Distribution.GeometricGrid.evalIntMul, Distribution.GeometricGrid.evalIntAdd, Readable.vector]\n" ~
            "  simp only [" ~ (["source"] ~ input.stateHelpers).join(", ") ~ ", checkedArray, writeRow, sampleChecked, check, draw, evaluatedChecked,\n" ~
            "    forUntil, PSI.forUntilPacked, recursiveAt, sample, assign, ok, branch, fault, ret, Option.some_bind]\n" ~
            "  try simp only [PSI.applyKernel]\n" ~
            "  simp only [PSI.replaceEntry, eqZ, subZ, nonzeroZ, naturalPosition, Functions.floorN, Functions.floorR,\n" ~
            "    Functions.nonzeroZ, Functions.mulZ, Functions.addZ, realOfNat, toInt, toReal, toRat, negZ, mulZ, addZ, Function1.apply,\n" ~
            "    Function2.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, if_true, Tensor.pairValue,\n" ~
            "    consField, Option.some_bind, Tensor.consValue, Tensor.nilValue, fields, PSI.fieldValues, Option.map]\n  rfl" :
            input.promotedState ?
            "conv_rhs => simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons, Readable.vector,\n" ~
            "    Distribution.Convolution.eval_mul, Distribution.Convolution.eval_add,\n" ~
            "    Distribution.GeometricGrid.evalIntMul, Distribution.GeometricGrid.evalIntAdd]\n" ~
            (input.promotedField ?
            "  simp only [" ~ (["source"] ~ input.stateHelpers).join(", ") ~ ", forUntilInts, forUntil, PSI.forUntilPacked, recursiveAt,\n" ~
            "    sampleChecked, assign, ret, ok, check, branch, sample, sampleReal, fault, Option.some_bind]\n" ~
            "  simp only [realOfNat, toInt, toReal, toRat, negZ, mulZ, addZ, Function1.apply, Function2.apply,\n" ~
            "    Functions.castNZ, Functions.castZQ, Functions.castQR, if_true, Tensor.pairValue, consField,\n" ~
            "    Option.some_bind, Tensor.consValue, Tensor.nilValue, fields, PSI.fieldValues, Option.map]\n  rfl" :
            "  simp only [" ~ (["source"] ~ input.stateHelpers).join(", ") ~ ", forUntilInts, PSI.forUntilPacked, recursiveAt,\n" ~
            "    sampleChecked, assign, ret, ok, check, branch, sample, fault, Option.some_bind]\n" ~
            "  simp only [toInt, toReal, toRat, negZ, mulZ, addZ, Function1.apply, Function2.apply, Functions.castNZ,\n" ~
            "    Option.some_bind, Tensor.consValue, Tensor.nilValue, fields, PSI.fieldValues, Option.map]\n  rfl") :
            input.promotedProjection ?
            "unfold source\n" ~
            "  first\n" ~
            "  | simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons, Readable.vector,\n" ~
            "      Distribution.Convolution.eval_mul, Distribution.Convolution.eval_add,\n" ~
            "      Distribution.GeometricGrid.evalIntMul, Distribution.GeometricGrid.evalIntAdd,\n" ~
            "      sample, assign, ret, sampleReal, branch, evaluated, PSI.closure, applyClosure, fieldAt,\n" ~
            "      realOfNat, toInt, toRat, toReal, Functions.castNZ, Functions.castZQ, Functions.castQR,\n" ~
            "      Function1.apply, Tensor.getValue, Tensor.pairValue, consField, Option.some_bind, if_true,\n" ~
            "      Tensor.consValue, Tensor.nilValue, fields, PSI.fieldValues, Option.map]\n" ~
            "    rfl\n" ~
            "  | simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons, Readable.vector,\n" ~
            "      realOfNat, toInt, toRat, toReal, Functions.castNZ, Functions.castZQ, Functions.castQR,\n" ~
            "      Function1.apply, Option.some_bind, if_true]\n" ~
            "    rfl" :
            // Evaluate the syntax under binders once, keeping signed powers
            // and their guards intact for kernel conversion.
            !input.wideInteger ?
            "simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons,\n" ~
            "    Distribution.Convolution.eval_mul, Distribution.Convolution.eval_add,\n" ~
            "    Distribution.GeometricGrid.evalIntMul, Distribution.GeometricGrid.evalIntAdd, Readable.vector]\n  rfl" :
            // Lift domain checks on a split literal before comparing with the source numeral.
            "simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons,\n" ~
            "    Functions.powNN, Functions.addN, Functions.mulN, Function2.apply, Option.some_bind, if_true]\n  rfl";
        source.translationProof="by\n  change _ = (original γ).evalDirect ξ ρ\n" ~
            "  unfold original\n  " ~ prove;
        if(rowKernel && report.composition !is null && report.composition.jointPrefix.length &&
            report.composition.cells.length > 1) {
            // Compare the packed state by conversion before expanding
            // both sides into every checked assignment continuation.
            source.translationProof="by\n  try rewrite (config := { transparency := .default }) [PSI.openArgument]\n  rfl";
        } else if(rowKernel && (report.composition is null || report.composition.cells.length == 1)) {
            import std.string : replace;
            // Small kernels often translate by conversion alone. Keep
            // structural application available for dependent arguments.
            source.translationProof="by\n  first\n  | try rewrite (config := { transparency := .default }) [PSI.openArgument]\n" ~
                "    psi_row_convert\n  | change _ = (original γ).evalDirect ξ ρ\n    unfold original\n    " ~
                prove.replace("\n","\n  ");
        }
    } else if(fd.params.length && !presentation && input.recursive && !input.rankProofs.length) {
        // This branch has no separate rank or row conversion. The
        // outer application of a lambda evaluates by definition, with
        // the same environment and argument for any reported result.
        source.translationProof="rfl";
    } else if(input.checkedLets && !input.rankProofs.length) {
        // Nested checked lets repeat the continuation at each success
        // marker. Expose the source binds before kernel conversion, while
        // keeping distribution operations and the qsym proof DAG shared.
        source.translationProof="by\n  simp only [source, sampleChecked, check, draw, evaluatedChecked, " ~
            "sample, assign, ok, branch, fault, ret, Option.some_bind]\n  rfl";
    }
    if(checked && fd.params.length) {
        import qsymrankrows : rankRows;
        auto rows = rankRows(fd);
        if(rows.valid) {
            auto proof = rows.proof(fd.params[0].vtype,presentation);
            source.translationProof = presentation ?
                "congrArg some (funext fun arg => " ~ proof ~ ")" : proof;
        }
    }
    if(input.recursive && checked && !fd.params.length) {
        import qsyminspection : inspection, inspectedHelper;
        auto step=inspection(fd);
        if(!step.term) if(auto f=inspectedHelper(fd)) step=inspection(f,true);
        if(step.term) {
            source.model~="\n" ~ import("model/PSIInspection.lean");
            if(step.extended) {
                source.model~="\n" ~ import("model/PSIInspectionTrace.lean");
                if(step.fixed.length) source.model~="\n" ~ import("model/PSIInspectionLeast.lean");
                source.probes=true;
            }
            import qsymleansource : inspectionFields;
            source.translationProof=step.helper ? inspectionFields(step.helper,step.proof()) : step.proof();
        }
    }
    if(source.translationProof=="rfl" && !source.probes && source.run=="source.run" && input.unions)
        if(auto split=prefixProof(result,input)) {
            source.model~="\n" ~ import("model/PSIPrefix.lean");
            source.translationProof=split;
        }
    auto code=observationCertificate(arena,syntax,result,projected ? Report.init : report,
        !projected && expectation,source,checked && !success,success || !normalize,errorOnly,projected,cdf);
    checkAndWrite(path,code);
    return shown;
}

// Compare assignments in the two programs under fresh variables. Otherwise
// conversion at every use in the suffix expands all preceding functional
// updates. Use the ordinary conversion proof for unaligned translations.
private string prefixProof(FunctionResult result, Source input) {
    import qsym.binding : BoundOp;
    import qsym.types : TypeKind;
    import std.algorithm : canFind;
    import std.array : appender;
    auto b=result.bindings;
    if(!input.assignmentGuards.canFind(true)) return null;
    if(b is null || result.lowered || result.scalarOnly || b.dependent || b.telescope) return null;
    auto root=result.reduction.input;
    auto ty=b.type(root);
    foreach(_; 0..2) {
        auto view=b.typePool.view(ty);
        if(view.kind!=TypeKind.distribution) return null;
        ty=view.fields[0];
    }
    auto proof=appender!string();
    proof.put(text("\n  MatchesRun.result (b := ",b.leanType(ty),") (e := BindingCertificate.t",
                   root.id," γ) (s := source) (ξ := ξ) (ρ := ρ) ("));
    auto node=b.node(root);
    size_t closes=1;
    foreach_reverse(guarded; input.assignmentGuards) {
        if(guarded) {
            if(node.op!=BoundOp.conditional) return null;
            node=b.node(b.at(node.b));
            proof.put("\n    .guard rfl rfl (");
            ++closes;
        }
        if(node.op!=BoundOp.apply) return null;
        auto fn=b.node(b.at(node.a));
        if(fn.op!=BoundOp.lambda) return null;
        proof.put(text("\n    .step (a := ",b.leanType(b.type(b.at(node.b))),") rfl (fun _ =>"));
        node=b.node(b.at(fn.a));
        ++closes;
    }
    proof.put("\n    ⟨rfl⟩");
    foreach(_; 0..closes) proof.put(")");
    return proof.data;
}

// Never replace a requested file with a failed proof. No PSI text is run as
// a command. The same file can be checked again with lake env lean.
void checkAndWrite(string path,string code) {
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
    auto args=lake?["lake","env","lean","-s65536"]:["lean","-s65536"];
    // Large traces can exhaust memory retaining Lean's command snapshots.
    // Pass the same file to the synchronous driver, with the project and
    // import path selected exactly as for the standard checker.
    string driver;
    scope(exit) if(driver.length && exists(driver)) remove(driver);
    if(environment.get("PSI_LEAN_STREAM")=="1") {
        driver=buildPath(dirName(destination),"PsiReplay_" ~ text(randomUUID()) ~ ".lean");
        write(driver,import("model/PSIReplay.lean"));
        args~=["-j1","--run",driver];
    }
    args~=tmp;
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
