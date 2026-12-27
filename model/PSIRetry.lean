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
    (h : 0 ≤ p ∧ p ≤ 1) : Program ℝ :=
  sampleReal (recursive (retryStep p again h)) (fun _ => stop)

def retryChecked (p : ℚ) (again : Bool) (stop : Checked ℝ)
    (h : 0 ≤ p ∧ p ≤ 1) : Checked ℝ :=
  sample (recursive (retryStep p again h)) (fun _ => stop)

private def stage (body : Program α → Program α) (n : ℕ) : Program α :=
  ⟨Atomic.iterateKernel (fun f _ => (body ⟨f ()⟩).run) n ()⟩

/-- Move a continuation through a staged decision. The base case
is separate because the action can itself be a partial computation. -/
private theorem stage_map (a : Program α → Program α) (b : Program β → Program β)
    (f : Program α → Program β) (base : f (stage a 0) = stage b 0)
    (step : ∀ x, f (a x) = b (f x)) (n : ℕ) :
    f (stage a n) = stage b n :=
  Nat.rec (motive := fun m => f (stage a m) = stage b m) base
    (fun m ih => (step (stage a m)).trans (congrArg b ih)) n

private theorem checked_flip (p : ℚ) (h : 0 ≤ p ∧ p ≤ 1) (k : Bool → Checked α) :
    sampleChecked (draw (flip p h)) k = sample (flip p h) k :=
  let hm : Value.not (Value.nonzero (some (1 : ℝ))) = some false :=
    congrArg Value.not (Known.nonzero_true rfl one_ne_zero)
  congrArg (sample (flip p h)) (funext fun b =>
    (congrArg (fun test => branch test fault (sample ⟨some (.dirac b)⟩ k)) hm).trans
      (show branch (some false) fault (sample ⟨some (.dirac b)⟩ k) = k b from rfl))

/-- Running the terminal action after the decision agrees at every stage
with evaluating it on the successful branch, even for partial actions. -/
theorem retryThen_stages (p : ℚ) (again : Bool) (stop : Program ℝ)
    (h : 0 ≤ p ∧ p ≤ 1) (n : ℕ) :
    sampleReal (stage (retryStep p again h) n) (fun _ => stop) =
    stage (fun self => sampleReal (flip p h) fun b =>
      branch (some b) (if again then self else stop)
        (if again then stop else self)) n :=
  stage_map (retryStep p again h)
    (fun self => sampleReal (flip p h) fun b =>
      branch (some b) (if again then self else stop)
        (if again then stop else self))
    (fun x => sampleReal x (fun _ => stop)) rfl (fun prev =>
    match again, prev, stop with
    | true, ⟨none⟩, ⟨none⟩ => rfl
    | true, ⟨none⟩, ⟨some _⟩ => rfl
    | true, ⟨some _⟩, ⟨none⟩ => rfl
    | true, ⟨some _⟩, ⟨some _⟩ => rfl
    | false, ⟨none⟩, ⟨none⟩ => rfl
    | false, ⟨none⟩, ⟨some _⟩ => rfl
    | false, ⟨some _⟩, ⟨none⟩ => rfl
    | false, ⟨some _⟩, ⟨some _⟩ => rfl) n

theorem retryChecked_stages (p : ℚ) (again : Bool) (stop : Checked ℝ)
    (h : 0 ≤ p ∧ p ≤ 1) (n : ℕ) :
    sample (stage (retryStep p again h) n) (fun _ => stop) =
    stage (fun self => sampleChecked (draw (flip p h)) fun b =>
      branch (some b) (if again then self else stop)
        (if again then stop else self)) n :=
  stage_map (retryStep p again h)
    (fun self => sampleChecked (draw (flip p h)) fun b =>
      branch (some b) (if again then self else stop)
        (if again then stop else self))
    (fun x => sample x (fun _ => stop)) rfl (fun prev =>
    Eq.trans (b := sample (flip p h) (fun b =>
      branch (some b) (if again then sample prev (fun _ => stop) else stop)
        (if again then stop else sample prev (fun _ => stop))))
      (match again, prev, stop with
      | true, ⟨none⟩, ⟨none⟩ => rfl
      | true, ⟨none⟩, ⟨some _⟩ => rfl
      | true, ⟨some _⟩, ⟨none⟩ => rfl
      | true, ⟨some _⟩, ⟨some _⟩ => rfl
      | false, ⟨none⟩, ⟨none⟩ => rfl
      | false, ⟨none⟩, ⟨some _⟩ => rfl
      | false, ⟨some _⟩, ⟨none⟩ => rfl
      | false, ⟨some _⟩, ⟨some _⟩ => rfl)
      (checked_flip p h _).symm) n

end
end QSym.PSI
