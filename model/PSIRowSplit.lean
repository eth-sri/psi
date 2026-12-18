namespace QSym.PSI
noncomputable section

/-- A pattern's residual row uses a natural offset and a checked width.
    Its partial lookup still reads the original row. -/
def rowSegment [RowChoice α] (xs : Option (Row α)) (first size : Option ℕ) : Option (Row α) :=
  packMember size (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) size)
    (readEntry xs (addN first (some i))))

-- The loop counter is total. Prepending it to a possibly partial state
-- must preserve the domain of the state.
private theorem prependState (x : α) (y : Option β) (k : α × β → Option γ) :
    (Tensor.pairValue (some x) y).bind k = y.bind fun z => k (x,z) := by
  cases y <;> rfl

private theorem assignSome (x : α) (k : α → Program β) :
    assign (some x) k = k x := rfl

-- Both sides of a split are evaluated before the pattern is bound.
-- Keep their assignments in source order. Only the total projections
-- and a direct application to a field need simplification.
private theorem applyRight (f : Function2 α β γ) (x : Option α) (y : Option β)
    (k : γ → Program δ) :
    assign y (fun b => assign (f.apply x (some b)) k) =
      assign (f.apply x y) k := by
  cases y <;> cases x <;> rfl

macro "psi_split_range_translation" : tactic => `(tactic| (
  conv_rhs => simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons, Readable.vector,
    Distribution.Convolution.eval_mul, Distribution.Convolution.eval_add, evalIntAdd, evalNatAdd, evalIntMul,
    repeatInitial, repeatDecrement, rangeInitial, readRangeIndex,
    readCounter, Option.map, Value.mask, counterAdvance, integralEndpoint]
  conv_rhs => simp only [rangeAdvance, prependState]
  conv_lhs =>
    simp only [assignSome]
    try simp only [addN, addZ, addQ, mulN, mulZ, mulQ, applyRight]
  rfl))

end
end QSym.PSI
