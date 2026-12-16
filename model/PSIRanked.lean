namespace QSym.PSI
open Distribution Distribution.Atomic
noncomputable section
variable {σ α : Type}

/-- One source unfolding as a function of the interpretation of recursive calls. -/
def unfoldCalls (body : (σ → Program α) → σ → Program α)
    (f : σ → Option (D α)) (x : σ) : Option (D α) :=
  (body (fun y => ⟨f y⟩) x).run

private def unfoldStage (body : (σ → Program α) → σ → Program α)
    (prev : ℕ → Option (D (σ → Option (D α)))) (n : ℕ) :=
  Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))))
    (diracValue (some (fun _ : σ => zeroValue (α := α))))
    (bindValue ((Functions.subN.apply (some n) (some 1)).bind prev)
      (some fun f => diracValue (some (unfoldCalls body f))))

/-- The staged kernel emitted for inspection inside a recursive call. Building
    a callback does not evaluate its body. Applying it at x uses rank x + 1
    stages, even when the callback inspects a distribution discontinuously. -/
def stagedAt (rank : σ → ℕ) (body : (σ → Program α) → σ → Program α) (x : σ) : Program α :=
  let stage := Recursion.fixedValue (some fun prev => some (unfoldStage body prev))
  ⟨bindValue (stage.bind fun g => (addN (some (rank x)) (some 1)).bind g)
    (some fun f => f x)⟩

/-- The source still denotes the ordinary zero-seeded fixed point. Substituting
    a finite construction requires a proof for the actual source body. -/
theorem recursiveAt_eq_stagedAt (rank : σ → ℕ) (body : (σ → Program α) → σ → Program α)
    (h : ReadsLower rank (unfoldCalls body)) :
    recursiveAt body = stagedAt rank body := by
  have step : stageStep (unfoldCalls body) (fun _ => zeroValue) =
      unfoldStage body := by
    funext prev n
    cases n with
    | zero => simp [unfoldStage, stageStep, Binding.conditionalValue, Value.not, Functions.nonzeroZ, Functions.castNZ, Function1.apply]; rfl
    | succ n =>
      simp [unfoldStage, stageStep, Binding.conditionalValue, Value.not, Functions.nonzeroZ, Functions.castNZ,
        Function1.apply, Functions.subN, Function2.apply, show (n : ℤ) + 1 ≠ 0 by omega]
      rfl
  funext x
  apply congrArg Program.mk
  have exactStage := run_ranked_stages h x (fun _ => zeroValue)
  rw [step] at exactStage
  simp only [addN, Functions.addN, Function2.apply, Option.some_bind, if_true]
  exact exactStage.symm

private theorem bindCheckedOk (v : α) (k : α → Checked β) : sampleChecked (ok (some v)) k = k v := by
  apply congrArg Program.mk
  change Binding.conditionalValue (Value.not (Value.nonzero (some (1 : ℝ)))) _ (k v).run = _
  simp [Binding.conditionalValue, Value.not, Value.nonzero]

private theorem bindCheckedFault (k : α → Checked β) : sampleChecked fault k = fault := by
  apply congrArg Program.mk
  change Binding.conditionalValue (Value.not (Value.nonzero (some (0 : ℝ)))) _ _ = _
  simp [Binding.conditionalValue, Value.not, Value.nonzero]
  rfl

private theorem branchSome (b : Bool) (u v : Program α) : branch (some b) u v = if b then u else v := by
  cases b <;> simp [branch, Binding.conditionalValue]

private theorem assignSome (v : α) (k : α → Program β) : assign (some v) k = k v := rfl

private theorem andSome (u v : Bool) : Value.and (some u) (some v) = some (u && v) := by
  cases u <;> rfl

private theorem sampleCheckedIf {p : Prop} [Decidable p] (u v : Checked α) (k : α → Checked β) :
    sampleChecked (if p then u else v) k = if p then sampleChecked u k else sampleChecked v k := by
  split <;> rfl

private theorem floorDivSmaller (n : ℕ) (d : ℝ) (hn : 0 < n) (hd : 1 < d) :
    ⌊(n : ℝ) * d⁻¹⌋₊ < n := by
  have pos : 0 < d := lt_trans zero_lt_one hd
  apply (Nat.floor_lt (by positivity)).2
  rw [← div_eq_mul_inv]
  exact div_lt_self (by positivity) hd

-- Normalize deterministic tests and checked arguments, keeping inspections
-- opaque. Every use of the recursive hypothesis must justify a strict loss
-- of rank in its own branch, including calls beneath a sampled continuation.
macro "psi_ranked_translation " rank:term : tactic => `(tactic| (
  rw [recursiveAt_eq_stagedAt $rank]
  · rfl
  · intro n f g ih
    simp [unfoldCalls, check, eqZ, toInt, nonzeroZ, subZ, addZ, mulZ, Functions.castNZ,
      Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.leN, Functions.ltN,
      Functions.subN, Function2.apply, Function1.apply, Value.not, andSome, branchSome,
      assignSome, fields, PSI.fieldValues, consField, evaluatedChecked, bindCheckedOk, bindCheckedFault,
      sampleCheckedIf, realOfNat, toRat, toReal, Functions.castZQ, Functions.castQR, addR, Value.add,
      mulQ, Functions.mulQ, Functions.invQ, Functions.floorN, Functions.leZ, Value.mask]
    try split_ifs
    all_goals simp (disch := first | omega | (simp; omega) |
      (simp; apply floorDivSmaller <;> first | omega | norm_num))
      [*, bindCheckedOk, bindCheckedFault, branchSome, assignSome]
))

end
end QSym.PSI
