namespace QSym.PSI
noncomputable section

def recordMaximum (x y : Option ℕ) : Option ℕ :=
  Functions.floorN.apply (Functions.maxR.apply (realOfNat x) (realOfNat y))

/-- Evaluate the maximum child height of a finite row. A missing child
    height remains undefined, including when a sibling has a known height. -/
def recordRowHeight (xs : Option (Row α)) (height : Option α → Option ℕ) : Option ℕ :=
  let fold := Recursion.fixedValue (some fun previous => some fun n : ℕ =>
    let i := Functions.subN.apply (some n) (some 1)
    RowChoice.select (Value.not (nonzeroZ (toInt (some n)))) (some 0)
      (recordMaximum (i.bind previous) (height (readEntry xs i))))
  fold.bind fun f => (rowLength xs).bind f

/-- A traversal that only recurs at immediate children has one call level
    per node on the longest root-to-leaf path. -/
def recordTraverse (height : σ → Option ℕ) (body : (σ → Program α) → σ → Program α)
    (x : σ) : Program α :=
  finiteSteps (height x) (some x) body

end
end QSym.PSI
