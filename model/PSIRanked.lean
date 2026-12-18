namespace QSym.PSI
open Distribution Distribution.Atomic Distribution.Atomic.Lexicographic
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

private theorem staged_run (rank : σ → ℕ) (body : (σ → Program α) → σ → Program α) (x : σ) :
    (stagedAt rank body x).run =
      (unfoldCalls body)^[rank x + 1] (fun _ => zeroValue) x := by
  have step : stageStep (unfoldCalls body) (fun _ => zeroValue) =
      unfoldStage body := by
    funext prev n
    cases n with
    | zero => simp [unfoldStage, stageStep, Binding.conditionalValue, Value.not,
        Functions.nonzeroZ, Functions.castNZ, Function1.apply]; rfl
    | succ n =>
      simp [unfoldStage, stageStep, Binding.conditionalValue, Value.not, Functions.nonzeroZ, Functions.castNZ,
        Function1.apply, Functions.subN, Function2.apply, show (n : ℤ) + 1 ≠ 0 by omega]
      rfl
  have exactStage := run_finite_stage (unfoldCalls body) (fun _ => zeroValue) (rank x + 1) x
  rw [step] at exactStage
  simp only [stagedAt, addN, Functions.addN, Function2.apply, Option.some_bind, if_true]
  exact exactStage

/-- The source still denotes the ordinary zero-seeded fixed point. Substituting
    a finite construction requires a proof for the actual source body. -/
theorem recursiveAt_eq_stagedAt (rank : σ → ℕ) (body : (σ → Program α) → σ → Program α)
    (h : ReadsLower rank (unfoldCalls body)) :
    recursiveAt body = stagedAt rank body := by
  funext x
  apply congrArg Program.mk
  change (recursiveAt body x).run = (stagedAt rank body x).run
  rw [staged_run]
  have sol := run_ranked_stages h x (fun _ => zeroValue)
  rw [run_finite_stage] at sol
  exact sol.symm

/-- During one row, calls to a smaller primary argument see completed
    rows. Other calls use the previous stage of the current row. -/
def stageRows (major minor : σ → ℕ) (body : (σ → Program α) → σ → Program α)
    (outer : σ → Program α) (x : σ) : Program α :=
  stagedAt minor (fun inner => body fun y =>
    branch (Functions.ltN.apply (some (major y)) (some (major x))) (outer y) (inner y)) x

/-- The fixed point agrees with lexicographic evaluation when each input
    reads finitely many predecessors. The secondary rank may increase without
    a uniform bound when the primary rank decreases. -/
theorem recursiveAt_eq_stageRows (major minor : σ → ℕ) (body : (σ → Program α) → σ → Program α)
    (h : ReadsFinite (Before major minor) (unfoldCalls body)) :
    recursiveAt body = stagedAt major (stageRows major minor body) := by
  have rowEq : unfoldCalls (stageRows major minor body) =
      row major minor (unfoldCalls body) (fun _ => zeroValue) := by
    funext outer x
    simp only [unfoldCalls, stageRows, staged_run, row]
    apply congrArg (fun step : (σ → Option (D α)) → σ → Option (D α) =>
      step^[minor x + 1] (fun _ => zeroValue) x)
    funext inner
    change _ = unfoldCalls body (fun y => if major y < major x then outer y else inner y)
    unfold unfoldCalls
    apply congrArg (fun f => fun t => (body f t).run)
    funext y
    by_cases a : major y < major x <;>
      simp [branch, Binding.conditionalValue, Functions.ltN, Function2.apply, a]
  funext x
  apply congrArg Program.mk
  change (recursiveAt body x).run = (stagedAt major (stageRows major minor body) x).run
  rw [staged_run, rowEq]
  have fixed := functionValue_stable (unfoldCalls body) (some x)
    (wellFoundedValue (wf major minor) (unfoldCalls body) x)
    (h.stable (wf major minor) x)
  exact fixed.trans (congrFun (Lexicographic.exact (fun _ => zeroValue) h.below) x).symm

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

private theorem natDiv_eq (x y : ℕ) : Nat.div x y = x / y := rfl

macro "psi_expose_calls" : tactic => `(tactic| (
    simp [unfoldCalls, check, eqZ, toInt, nonzeroZ, subZ, addZ, mulZ, Functions.castNZ,
      Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.leN, Functions.ltN,
      Functions.subN, Functions.divN, natDiv_eq, Function2.apply, Function1.apply, Value.not, andSome, branchSome,
      assignSome, fields, PSI.fieldValues, consField, evaluatedChecked, bindCheckedOk, bindCheckedFault,
      sampleCheckedIf, realOfNat, toRat, toReal, Functions.castZQ, Functions.castQR, addR, Value.add,
      mulQ, Functions.mulQ, Functions.invQ, Functions.floorN, Functions.leZ, Value.mask]
    try split_ifs
))

-- Normalize deterministic tests and checked arguments, keeping inspections
-- opaque. Every use of the recursive hypothesis must justify a strict loss
-- of rank in its own branch, including calls beneath a sampled continuation.
macro "psi_ranked_translation " rank:term : tactic => `(tactic| (
  rw [recursiveAt_eq_stagedAt $rank]
  · rfl
  · intro n f g ih
    psi_expose_calls
    all_goals simp (disch := first | omega | (simp; omega) |
      (simp; apply floorDivSmaller <;> first | omega | norm_num))
      [*, bindCheckedOk, bindCheckedFault, branchSome, assignSome]
))

-- Normalize a projection from a rebuilt tuple at any concrete index.
private theorem caseField {β : Type} {n : ℕ} (v : β) (tail : Fin n → β) (i : Fin (n+1)) :
    Fin.cases (motive := fun _ => β) v tail i =
      if h : i.val = 0 then v else tail ⟨i.val - 1, by omega⟩ := by
  cases i using Fin.cases <;> simp

-- In a deterministic control-flow branch one predecessor can suffice.
-- Lean infers its argument from the body before checking that it is earlier.
macro "psi_lex_translation " major:term "," minor:term : tactic => `(tactic| (
  rw [recursiveAt_eq_stageRows $major $minor]
  · rfl
  · intro x
    psi_expose_calls
    all_goals try simp [*, bindCheckedOk, bindCheckedFault, branchSome, assignSome]
    all_goals
      refine' ⟨[_], _⟩
      rotate_left
      intro f g h
      rw [h _]
      all_goals first | exact List.Mem.head _ | (simp [Distribution.Atomic.Lexicographic.Before, caseField]; omega)
))

end
end QSym.PSI
