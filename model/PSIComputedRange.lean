namespace QSym.PSI
noncomputable section

open scoped QSym.Readable in
private theorem evalNatMul {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .natural)) :
    (x*y).eval ξ ρ = Functions.mulN.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

-- Use the decidable natural order for a computed bound. Underflow
-- remains undefined, just as it is in the checked source arithmetic.
private theorem rangeSubtraction (x y : ℕ) :
    Functions.subN.apply (some x) (some y) =
      if y ≤ x then some (x - y) else none := by
  simp [Function2.apply, Functions.subN]

private theorem rangeAssignNat {α : Type} (n : ℕ) (k : ℕ → Program α) :
    assign (some n) k = k n := rfl

-- A short range can have a computed endpoint that the source still
-- evaluates by value. Preserve the casts in arbitrary sampled values
-- while evaluating that endpoint. Congruence compares each sampling
-- step and branch without executing the remaining distribution.
macro "psi_computed_range_translation " program:ident : tactic => `(tactic| (
  first | conv_rhs => simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons, Readable.vector,
            Distribution.Convolution.eval_mul, Distribution.Convolution.eval_add, evalIntAdd, evalNatAdd, evalIntMul, evalNatMul,
            repeatInitial, repeatDecrement, rangeInitial, readRangeIndex,
            readCounter, Option.map, Value.mask, counterAdvance, integralEndpoint]
          unfold $program:ident
          conv_lhs => simp only [rangeAssignNat, rangeSubtraction, toInt, rangeCast]
          conv_rhs => simp only [rangeIndex, Option.map, rangeAdvance, rangeMul, rangeSubtraction]
          repeat'
            first
            | apply congrArg₂ Distribution.bindValue
              · rfl
              apply congrArg some
              funext v
            | apply Binding.conditional_congr
              · rfl
            | rfl
          done
        | psi_range_translation $program:ident
))

end
end QSym.PSI
