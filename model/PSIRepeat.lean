namespace QSym.PSI
noncomputable section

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
