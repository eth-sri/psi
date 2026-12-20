namespace QSym.PSI
noncomputable section
open Distribution

/-- A retry repeats the same decision on one branch. Leave its terminal
computation outside the atomic recursion so it can have a continuous law. -/
private def retryStep (p : ℚ) (again : Bool) (h : 0 ≤ p ∧ p ≤ 1) (self : Program Unit) :=
  sample (flip p h) fun b =>
    branch (some b) (if again then self else ret (some ()))
      (if again then ret (some ()) else self)

def retryThen (p : ℚ) (again : Bool) (stop : Program ℝ)
    (h : 0 ≤ p ∧ p ≤ 1 := by decide) : Program ℝ :=
  sampleReal (recursive (retryStep p again h)) (fun _ => stop)

def retryChecked (p : ℚ) (again : Bool) (stop : Checked ℝ)
    (h : 0 ≤ p ∧ p ≤ 1 := by decide) : Checked ℝ :=
  sample (recursive (retryStep p again h)) (fun _ => stop)

private def stage (body : Program α → Program α) (n : ℕ) : Program α :=
  ⟨Atomic.iterateKernel (fun f _ => (body ⟨f ()⟩).run) n ()⟩

private theorem stage_succ (body : Program α → Program α) (n : ℕ) :
    stage body (n+1) = body (stage body n) := rfl

/-- Running the terminal action after the decision agrees at every stage
with evaluating it on the successful branch, even for partial actions. -/
theorem retryThen_stages (p : ℚ) (again : Bool) (stop : Program ℝ)
    (h : 0 ≤ p ∧ p ≤ 1) (n : ℕ) :
    sampleReal (stage (retryStep p again h) n) (fun _ => stop) =
    stage (fun self => sampleReal (flip p h) fun b =>
      branch (some b) (if again then self else stop)
        (if again then stop else self)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stage_succ, stage_succ, ← ih]
    cases stage (retryStep p again h) n with
    | mk v =>
      cases stop with
      | mk t => cases again <;> cases v <;> cases t <;> rfl

private theorem checked_flip (p : ℚ) (h : 0 ≤ p ∧ p ≤ 1) (k : Bool → Checked ℝ) :
    sampleChecked (draw (flip p h)) k = sample (flip p h) k := by
  let body (b : Bool) := branch (Value.not (Value.nonzero (massValue (some (.dirac b))))) fault
      (sample ⟨some (.dirac b)⟩ k)
  have hb (b : Bool) : body b = k b := by
    have hm : Value.not (Value.nonzero (massValue (some (.dirac b)))) = some false := by
      change Value.not (Value.nonzero (some (1 : ℝ))) = _
      simp [Value.not, Value.nonzero]
    unfold body
    rw [hm]
    rfl
  change sample (flip p h) body = _
  rw [funext hb]

theorem retryChecked_stages (p : ℚ) (again : Bool) (stop : Checked ℝ)
    (h : 0 ≤ p ∧ p ≤ 1) (n : ℕ) :
    sample (stage (retryStep p again h) n) (fun _ => stop) =
    stage (fun self => sampleChecked (draw (flip p h)) fun b =>
      branch (some b) (if again then self else stop)
        (if again then stop else self)) n := by
  simp only [checked_flip]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stage_succ, stage_succ, ← ih]
    cases stage (retryStep p again h) n with
    | mk v =>
      cases stop with
      | mk t => cases again <;> cases v <;> cases t <;> rfl

end
end QSym.PSI
