namespace QSym.PSI
noncomputable section

/-- Each iteration binds the index in its checked PSI carrier and passes
updated locals to the remaining visits. Early returns bypass the rest. -/
def forRange (r : IndexRange) (index : ℤ → ι)
    (body : ι → σ → (σ → Program α) → Program α)
    (init : σ) (exit : σ → Program α) : Program α :=
  Nat.rec (motive := fun _ => ℤ → σ → Program α) (fun _ => exit)
    (fun _ next i state => body (index i) state (next (i + r.stride))) r.size r.first init

-- A range starts at an integer. Reading that slot in a natural-valued
-- loop variable uses the nonnegative part of the integer index.
private theorem rangeInitial (n : Option ℤ) :
    Functions.floorR.apply (Functions.castQR.apply (Functions.castZQ.apply n)) = n := by
  cases n <;> simp [Function1.apply, Functions.floorR, Functions.castZQ, Functions.castQR]

private theorem rangeIndex (n : Option ℤ) :
    Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply n)) =
      n.map Int.toNat := by
  cases n <;> simp [Function1.apply, Functions.floorN, Functions.castZQ, Functions.castQR, ← Int.floor_toNat]

-- Counter projections and arbitrary user indices may share a program.
-- Normalize the counter while leaving independently sampled indices alone.
private theorem readRangeIndex (state : ℤ × α) :
    Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (some state.1))) =
      some state.1.toNat := by
  rw [rangeIndex]
  rfl

private theorem rangeAdvance (x y : ℤ) :
    Functions.addZ.apply (some x) (some y) = some (x + y) := by
  simp [Function2.apply, Functions.addZ]

private theorem rangeMul (x y : ℤ) :
    Functions.mulZ.apply (some x) (some y) = some (x * y) := by
  simp [Function2.apply, Functions.mulZ]

private theorem rangeCast (x : ℕ) :
    Functions.castNZ.apply (some x) = some (x : ℤ) := by
  simp [Function1.apply, Functions.castNZ]

private theorem rangeRat (x : ℤ) :
    Functions.castZQ.apply (some x) = some (x : ℚ) := by
  simp [Function1.apply, Functions.castZQ]

private theorem rangeReal (x : ℚ) :
    Functions.castQR.apply (some x) = some (x : ℝ) := by
  simp [Function1.apply, Functions.castQR]

-- A lower endpoint is rounded up by negating the floor of its
-- negative. Cancel both signs when the endpoint is already natural.
private theorem integralEndpoint (n : ℕ) :
    Functions.mulZ.apply (some (-1)) (Functions.mulZ.apply (some (-1))
      (Functions.castNZ.apply (some n))) = some (n : ℤ) := by
  rw [rangeCast, rangeMul, rangeMul]
  simp

open scoped QSym.Readable in
private theorem evalNatAdd {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .natural)) :
    (x+y).eval ξ ρ = Functions.addN.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

open scoped QSym.Readable in
private theorem evalIntMul {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .integer)) :
    (x*y).eval ξ ρ = Functions.mulZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

open scoped QSym.Readable in
private theorem evalRatMul {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .rational)) :
    (x*y).eval ξ ρ = Functions.mulQ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

private theorem rangeQuotient_nonzero (x y : ℤ) (hy : y ≠ 0) :
    Functions.floorR.apply (Functions.castQR.apply
      (Functions.mulQ.apply (Functions.castZQ.apply (some x))
        (Functions.invQ.apply (Functions.castZQ.apply (some y))))) = some ⌊(x:ℚ) / y⌋ := by
  simp [Function1.apply, Function2.apply, Functions.floorR, Functions.castZQ,
    Functions.castQR, Functions.mulQ, Functions.invQ, hy, Rat.floor_cast, div_eq_mul_inv]
  simpa only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_inv] using Rat.floor_cast (α := ℝ) ((x:ℚ) * (y:ℚ)⁻¹)

private theorem rangeQuotient (x y : ℤ) :
    Functions.floorR.apply (Functions.castQR.apply
      (Functions.mulQ.apply (Functions.castZQ.apply (some x))
        (Functions.invQ.apply (Functions.castZQ.apply (some y))))) =
      if y = 0 then none else some ⌊(x:ℚ) / y⌋ := by
  by_cases h : y = 0
  · simp [h, Function1.apply, Function2.apply, Functions.floorR, Functions.castZQ, Functions.castQR,
      Functions.mulQ, Functions.invQ]
  · rw [if_neg h, rangeQuotient_nonzero x y h]

private theorem rangeNonzero (x : Option ℤ) :
    Functions.nonzeroZ.apply x = x.map (fun y => decide (y ≠ 0)) := by
  cases x <;> simp [Function1.apply, Functions.nonzeroZ]

private theorem bindIndex (x : ℤ) (f : ℤ → Option α) :
    ((some f).bind fun g => (some x).bind g) = f x := rfl

-- A loop carrying locals stores its index in the first component.
-- Rewriting every integer addition can also change a captured function
-- in the continuation. Start with just the addition on this state slot.
private theorem counterAdvance {β : Type} (state : ℤ × β) (step : ℤ) :
    Functions.addZ.apply (some state.1) (some step) = some (state.1 + step) :=
  rangeAdvance state.1 step

-- Keep the recursive body shared while simplifying the integer index.
-- Expanding general Option.bind here can duplicate every later step.
macro "psi_range_translation " program:ident : tactic => `(tactic| (
  conv_rhs => simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons, Readable.vector,
    Distribution.Convolution.eval_mul, Distribution.Convolution.eval_add, evalIntAdd, evalNatAdd, evalIntMul,
    repeatInitial, repeatDecrement, rangeInitial, readRangeIndex,
    readCounter, Option.map, Value.mask, counterAdvance, integralEndpoint]
  -- A promoted value in the body may come from a checked binding
  -- before the loop. Resolve the counter casts first, then normalize
  -- total arithmetic on both sides without expanding continuations.
  first | unfold $program:ident
          simp only [toRat, toReal]
          conv_rhs => simp only [rangeIndex, Option.map, rangeCast, rangeAdvance, rangeMul]
          simp only [negZ, addZ, mulZ, toInt, rangeCast, rangeAdvance, rangeMul, rangeRat, rangeReal]
          rfl
        -- Otherwise preserve casts in the loop body and prelude checks
        -- whenever possible. Try the definitional translation before
        -- reducing products such as negative offsets in slot comparisons.
        | rfl
        | conv_rhs => simp only [rangeMul]
          rfl
        | conv_rhs => simp only [rangeAdvance, rangeMul]
          rfl
        | conv_rhs =>
            simp only [rangeIndex, Option.map, rangeAdvance, rangeMul]
          rfl
        | conv_rhs =>
            simp only [rangeIndex, Option.map, rangeCast, rangeAdvance, rangeMul]
          rfl
        | conv_rhs =>
            try simp only [rangeIndex, Option.map, rangeCast, rangeAdvance, rangeMul]
            try rw [bindIndex]
            simp only [evalIntMul, evalRatMul, Expr.eval, Binding.Expr.eval, Binding.Env.cons, rangeCast,
              rangeAdvance, rangeMul, rangeNonzero, Option.map, Value.not]
          conv_rhs => simp only [rangeQuotient]
          conv_rhs => simp only [Functions.mulZ, Functions.addZ, Function2.apply]
          rfl
))

end
end QSym.PSI
