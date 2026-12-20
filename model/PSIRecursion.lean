namespace QSym.PSI
noncomputable section

/-- A recursive PSI function denotes a kernel on its arguments. An unfolding
gets the preceding kernel as the meaning of recursive calls. Use the same
partial fixed point and zero-initialized distribution approximants as μ₀.
This makes no termination or finite-support assumption. -/
def recursiveAt (body : (σ → Program α) → σ → Program α) (init : σ) : Program α :=
  let kernel := Distribution.Atomic.functionValue (some fun recCall =>
    some fun state => (body (fun x => ⟨recCall x⟩) state).run)
  ⟨kernel.bind (· init)⟩

/-- A half-open integer range with a runtime bound. Only the storage of
    the counter and carried variables depends on the tuple layout. -/
private def forUntilPacked (pack : Option ℤ → σ → Option τ)
    (counter : τ → ℤ) (locals : τ → σ) (lo hi : Option ℤ) (index : ℤ → ι)
    (body : ι → σ → (σ → Program α) → Program α)
    (initial : σ) (exit : σ → Program α) : Program α :=
  let first := negZ (Functions.floorR.apply (toReal (toRat (negZ lo))))
  assign (pack first initial) <| recursiveAt fun next state =>
    let i := some (counter state)
    branch (Functions.ltZ.apply i hi)
      (body (index (counter state)) (locals state) fun after =>
        assign (pack (addZ i (some 1)) after) next)
      (exit (locals state))

def forUntil (lo hi : Option ℤ) (index : ℤ → ι)
    (body : ι → σ → (σ → Program α) → Program α)
    (initial : σ) (exit : σ → Program α) : Program α :=
  forUntilPacked (fun i state => consField i (some state)) Prod.fst Prod.snd
    lo hi index body initial exit

/-- An integer counter followed solely by integers is a homogeneous
    tuple, with the counter occupying field zero. -/
def forUntilInts {n : ℕ} (lo hi : Option ℤ) (index : ℤ → ι)
    (body : ι → Fields n ℤ → (Fields n ℤ → Program α) → Program α)
    (initial : Fields n ℤ) (exit : Fields n ℤ → Program α) : Program α :=
  forUntilPacked (fun i state => Tensor.consValue i (some state))
    (fun state => state ⟨0, Nat.zero_lt_succ n⟩) (fun state j => state j.succ)
    lo hi index body initial exit

/-- With no live variables, just the signed position crosses the back edge. -/
def forCounter (lo hi : Option ℤ) (index : ℤ → ι)
    (body : ι → Program α → Program α) (exit : Program α) : Program α :=
  let first := negZ (Functions.floorR.apply (toReal (toRat (negZ lo))))
  assign first <| recursiveAt fun next i =>
    branch (Functions.ltZ.apply (some i) hi)
      (body (index i) (assign (addZ (some i) (some 1)) next))
      exit

/-- A nullary function has a single possible argument. -/
def recursive (body : Program α → Program α) : Program α :=
  recursiveAt (fun self _ => body (self ())) ()

/-- A fixed number of visits. Each fallthrough invokes the remaining visits
with the updated state. Early returns, rejection and failure bypass them.
The body is written once even when the count is large. -/
def repeatLoop (count : ℕ) (step : σ → (σ → Program α) → Program α)
    (init : σ) (exit : σ → Program α) : Program α :=
  Nat.rec (motive := fun _ => σ → Program α) exit
    (fun _ next state => step state next) count init

/-- The guard runs afresh at each visit. Only the back edge of the body
calls `next`. A return or failed observation skips the remaining visits.
The exit is inside the fixed point, so its effects take place only on the
selected path. -/
def whileLoop (cond : σ → Program Bool)
    (step : σ → (σ → Program α) → Program α)
    (init : σ) (exit : σ → Program α) : Program α :=
  recursiveAt (fun next x =>
    ⟨Distribution.bindValue (cond x).run (some fun b =>
      Binding.conditionalValue (some b) (step x next).run (exit x).run)⟩) init

/-- A guard may itself fail. Observe its outcome before branching, and
propagate a fault without entering the body or the exit. -/
def whileChecked (cond : σ → Checked Bool)
    (step : σ → (σ → Checked α) → Checked α)
    (init : σ) (exit : σ → Checked α) : Checked α :=
  recursiveAt (fun next x =>
    sampleChecked (cond x) fun b => branch (some b) (step x next) (exit x)) init

/-- A real-valued output uses the real integral observer, which retains
parameter charts when a guard integrates over a continuous source. -/
def whileLoopR (cond : σ → Program Bool)
    (step : σ → (σ → Program ℝ) → Program ℝ)
    (init : σ) (exit : σ → Program ℝ) : Program ℝ :=
  recursiveAt (fun next x =>
    ⟨Distribution.GraphFibre.realBindValue (cond x).run (some fun b =>
      Binding.conditionalValue (some b) (step x next).run (exit x).run)⟩) init

/-- A deterministic guard tests a partial Boolean directly. An undefined
test is undefined, even if the body and the exit return the same value. -/
def whileTest (cond : σ → Option Bool)
    (step : σ → (σ → Program α) → Program α)
    (init : σ) (exit : σ → Program α) : Program α :=
  recursiveAt (fun next x =>
    ⟨Binding.conditionalValue (cond x) (step x next).run (exit x).run⟩) init

-- The checked term carries an internal counter even when its number of
-- iterations is statically known. Prove the two counter operations total
-- before comparing that term with repeatLoop by definitional equality.
private theorem repeatInitial (n : ℕ) :
    Functions.floorN.apply (Functions.maxR.apply (some ((0:ℤ):ℝ))
      (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n))))) = some n := by
  simp [Function1.apply, Function2.apply, Functions.floorN, Functions.maxR, Functions.castNZ,
    Functions.castZQ, Functions.castQR]

-- The count of a signed repeat is its nonnegative part, including
-- zero visits for every negative value.
private theorem repeatSigned (n : ℤ) :
    Functions.floorN.apply (Functions.maxR.apply (some ((0:ℤ):ℝ))
      (Functions.castQR.apply (Functions.castZQ.apply (some n)))) = some n.toNat := by
  simp [Function1.apply, Function2.apply, Functions.floorN, Functions.maxR, Functions.castZQ,
    Functions.castQR, ← Int.floor_toNat]
  rw [← Int.cast_zero, ← Int.cast_max, Int.floor_intCast]
  omega

private theorem repeatDecrement (n : ℕ) :
    Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply
      (Functions.addZ.apply (Functions.castNZ.apply (some n))
       (Functions.mulZ.apply (some (-1)) (some 1))))) = some (n-1) := by
  simp [Function1.apply, Function2.apply, Functions.floorN, Functions.addZ, Functions.mulZ, Functions.castNZ,
    Functions.castZQ, Functions.castQR]
  rw [← sub_eq_add_neg, Nat.floor_sub_one, Nat.floor_natCast]

open scoped QSym.Readable in
private theorem evalIntAdd {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .integer)) :
    (x+y).eval ξ ρ = Functions.addZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

-- If every live variable is natural the state is a homogeneous vector.
private theorem readCounter {n : ℕ} (v : Fin (n+1) → ℕ) :
    Tensor.getValue (some v) (some 0) = some (v ⟨0, Nat.zero_lt_succ _⟩) := by
  simp [Tensor.getValue]

-- A sampled natural may be promoted to the real state of a repeat.
-- Prove the domain tests of the casts before reducing the state packing.
-- Keep these rewrites separate from the counter pass above so that the
-- cast chain remains visible to repeatInitial and repeatDecrement.
private theorem castRealKnown (n : ℕ) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n))) =
    some (((n : ℤ) : ℚ) : ℝ) := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]

-- An assigned quotient can be substituted only after proving that the
-- divisor is nonzero. A partial operation must stay in the source term.
private theorem repeatInverse {x : ℝ} (hx : x ≠ 0) :
    Value.inv (some x) = some x⁻¹ := by simp [Value.inv, hx]

private theorem repeatQuotient {x y : ℝ} (hy : y ≠ 0) :
    divR (some x) (some y) = some (x*y⁻¹) := by
  rw [divR, repeatInverse hy]
  rfl

macro "psi_repeat_translation " program:ident : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons, Readable.vector,
    Distribution.Convolution.eval_mul, Distribution.Convolution.eval_add, evalIntAdd,
    repeatInitial, repeatSigned, repeatDecrement, Tensor.pairValue, Tensor.consValue, Tensor.nilValue,
    Option.some_bind, Option.map, readCounter, Value.mask]
  first
  | rfl
  | unfold $program:ident
    simp only [realOfNat, toInt, toRat, toReal, castRealKnown, Option.some_bind, Option.map]
    first
    | rfl
    | simp (disch := norm_num [literalReal]) only [assign, Distribution.IndependentProduct.divLength,
        repeatQuotient, repeatInverse, Option.some_bind]
      rfl
))

end
end QSym.PSI
