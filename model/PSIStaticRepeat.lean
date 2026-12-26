namespace QSym.PSI
noncomputable section

/-- The internal counter of a statically unrolled loop is unobservable.
    Its value is irrelevant, but each update must have a value even when a
    later iteration ignores the state. Literal bits widen directly to
    integers. Larger numerals use the natural-number embedding. -/
private def initialTag (n : ℕ) : Option ℤ :=
  if n < 2 then some (n : ℤ) else Functions.castNZ.apply (some n)

private theorem initialTagTotal (n : ℕ) : Value.Defined (initialTag n) :=
  if h : n < 2 then ⟨_,if_pos h⟩ else
    (congrArg Value.Defined (show initialTag n = Functions.castNZ.apply (some n) from if_neg h)).mpr
      (Functions.castNZ.total (fun _ => trivial) _ ⟨_,rfl⟩)

private def startCount (n : ℕ) := Functions.floorN.apply (Functions.maxR.apply (some ((0:ℤ):ℝ))
  (Functions.castQR.apply (Functions.castZQ.apply (initialTag n))))

private def stepCount (n : ℕ) := Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply
  (Functions.addZ.apply (Functions.castNZ.apply (some n))
    (Functions.mulZ.apply (some (-1)) (some 1)))))

private theorem startTotal (n : ℕ) : Value.Defined (startCount n) :=
  Functions.floorN.total (fun _ => trivial) _ <|
    Functions.maxR.total (fun _ _ => trivial) _ _ ⟨_,rfl⟩ <|
      Functions.castQR.total (fun _ => trivial) _ <|
        Functions.castZQ.total (fun _ => trivial) _ (initialTagTotal n)

private theorem stepTotal (n : ℕ) : Value.Defined (stepCount n) :=
  Functions.floorN.total (fun _ => trivial) _ <|
    Functions.castQR.total (fun _ => trivial) _ <|
      Functions.castZQ.total (fun _ => trivial) _ <|
        Functions.addZ.total (fun _ _ => trivial) _ _
          (Functions.castNZ.total (fun _ => trivial) _ ⟨_,rfl⟩)
          (Functions.mulZ.total (fun _ _ => trivial) _ _ ⟨_,rfl⟩ ⟨_,rfl⟩)

private def taggedSteps (step : σ → (σ → Program α) → Program α)
    (exit : σ → Program α) : ℕ → ℕ × σ → Program α :=
  Nat.rec (motive := fun _ => ℕ × σ → Program α)
    (fun p => exit p.2)
    (fun _ next p => step p.2 (fun y => assign (consField (stepCount p.1) (some y)) next))

private theorem eraseTag (step : σ → (σ → Program α) → Program α)
    (exit : σ → Program α) (n : ℕ) (t : Option ℕ) (ht : Value.Defined t) (x : σ)
    (ih : ∀ i y, repeatLoop n step y exit = taggedSteps step exit n (i,y)) :
    repeatLoop n step x exit = assign (consField t (some x)) (taggedSteps step exit n) :=
  ht.elim fun i hi =>
    (ih i x).trans (congrArg (fun v =>
      assign (consField v (some x)) (taggedSteps step exit n)) hi.symm)

def repeatPacked (n : ℕ) (step : σ → (σ → Program α) → Program α)
    (x : σ) (exit : σ → Program α) : Program α :=
  assign (consField (startCount n) (some x)) (taggedSteps step exit n)

/-- The packed implementation preserves the whole program, including
    partial updates, rejection and early exits. -/
theorem repeatPacked_eq : @repeatLoop = @repeatPacked :=
  funext fun _ => funext fun _ => funext fun n => funext fun step =>
    funext fun x => funext fun exit =>
      eraseTag step exit n _ (startTotal n) x <|
        Nat.rec (motive := fun k => ∀ i y,
            repeatLoop k step y exit = taggedSteps step exit k (i,y))
          (fun _ _ => rfl)
          (fun k ih i y => congrArg (step y) <| funext fun z =>
            eraseTag step exit k _ (stepTotal i) z ih) n

/-- The tuple layout retains a one-element homogeneous suffix. -/
private def box (x : σ) : Fields 1 σ := Fin.cases x Fin.elim0
private def unbox (x : Fields 1 σ) : σ := x ⟨0,of_decide_eq_true rfl⟩

def repeatPackedOne (n : ℕ) (step : σ → (σ → Program α) → Program α)
    (x : σ) (exit : σ → Program α) : Program α :=
  repeatPacked n (fun s next => step (unbox s) (fun y => next (box y)))
    (box x) (fun s => exit (unbox s))

theorem repeatPackedOne_eq : @repeatLoop = @repeatPackedOne :=
  funext fun _ => funext fun _ => funext fun n => funext fun step =>
    funext fun x => funext fun exit =>
      let step' := fun s (next : Fields 1 _ → Program _) => step (unbox s) (fun y => next (box y))
      let exit' := fun s => exit (unbox s)
      Eq.trans
        (Nat.rec (motive := fun k => ∀ z, repeatLoop k step z exit = repeatLoop k step' (box z) exit')
          (fun _ => rfl) (fun _ ih z => congrArg (step z) (funext ih)) n x)
        (congrArg (fun f => @f (Fields 1 _) _ n step' (box x) exit') repeatPacked_eq)

abbrev Visits := {σ α : Type} → ℕ → (σ → (σ → Program α) → Program α) →
  σ → (σ → Program α) → Program α

end
end QSym.PSI

#qsym_check_axioms QSym.PSI.repeatPacked_eq
#qsym_check_axioms QSym.PSI.repeatPackedOne_eq
