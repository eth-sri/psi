namespace QSym.PSI

/-- Compare a shared query once, then compare its continuation with the
same arbitrary thunk on both sides. The joint may be undefined. -/
private theorem visit_step {Γ : List Binding.Ty} {a b : Binding.Ty}
    (ξ : Env) (ρ : Binding.Env Γ)
    (tail : Binding.Expr (.arrow .unit (.distribution b) :: Γ) a)
    (query : Binding.Expr (.unit :: Γ) (.distribution b))
    (event : Program b.denote) (rest : Program b.denote → Option a.denote)
    (h : event.run = query.evalDirect ξ (ρ.cons (some ())))
    (k : ∀ d : Unit → Option (Distribution.D b.denote), rest ⟨d ()⟩ =
      tail.evalDirect ξ (ρ.cons (some d))) :
    rest event = (Binding.Expr.app (.lam tail) (.lam query)).evalDirect ξ ρ := by
  have he : event = ⟨query.evalDirect ξ (ρ.cons (some ()))⟩ := congrArg Program.mk h
  rw [he]
  exact k (fun _ => query.evalDirect ξ (ρ.cons (some ())))

-- Keep the source observation on the source side. Only the joint program
-- is abstracted, so the continuation still compares the original operations.
open Lean Meta Elab Tactic in
elab "psi_visit_step" : tactic => liftMetaTactic fun g => g.withContext do
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | failure
  let l := l.headBeta.consumeMData
  unless l.isAppOf ``Program.run && r.isAppOf ``Binding.Expr.evalDirect do failure
  let src := l.appArg!.consumeMData
  let src ← if src.isLet then pure src else do
    let some v ← unfoldDefinition? src | failure
    pure v.consumeMData
  let .letE n _ v body _ := src | failure
  unless v.isApp do failure
  let value := mkApp v.appFn! (.bvar 0)
  let rest := Lean.mkLambda n .default (← inferType v.appArg!)
    (.app l.appFn! (body.instantiate1 value))
  let e ← whnf r.appArg!
  unless e.isAppOf ``Binding.Expr.app do failure
  let tail ← whnf e.appFn!.appArg!
  let query ← whnf e.appArg!
  unless tail.isAppOf ``Binding.Expr.lam && query.isAppOf ``Binding.Expr.lam do failure
  let f ← mkAppM ``visit_step #[r.getAppArgs[2]!, r.getAppArgs[3]!, tail.appArg!,
    query.appArg!, v.appArg!, rest]
  g.apply f

end QSym.PSI
