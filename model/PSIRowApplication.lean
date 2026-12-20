namespace QSym.PSI

/-- A loop packs its initial state before entering the recursive kernel.
The binding evaluator evaluates the function before its argument. Both
options have to be defined, and neither depends on the other. -/
theorem applyKernel {σ α : Type} (initial : Option σ)
    (step : Option ((σ → Option (Distribution.D α)) → Option (σ → Option (Distribution.D α)))) :
    (initial.bind fun x => (Distribution.Atomic.functionValue step).bind fun f => f x) =
      (Distribution.Atomic.functionValue step).bind (fun f => initial.bind f) := by
  cases initial <;> cases Distribution.Atomic.functionValue step <;> rfl

#qsym_check_axioms applyKernel

end QSym.PSI

/- Try conversion on the original DAG first. Put a local limit on reduction
of nested fixed points so a structural proof can take over. -/
open Lean Elab Tactic in
elab "psi_row_convert" : tactic => do
  withCurrHeartbeats do
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 500000000 }) do
        evalTactic (← `(tactic| rfl)))
      fun ex => do
        if ex.isMaxHeartbeat then throwError "use structural kernel translation"
        else throw ex
