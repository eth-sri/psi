/- A location selects an optional cell and a pure way to rebuild its
   parent. Neither operation re-evaluates the index. In particular, a
   method can return a value while writing its new receiver back. -/
namespace QSym.PSI
noncomputable section

def locateVector [RowChoice α] {n : ℕ} (xs : Option (Fields n α)) (i : Option ℕ)
    (use : Option α → (Option α → Option (Fields n α)) → Checked β) : Checked β :=
  check (Functions.ltN.apply i (some n)) (use (Tensor.getValue xs i) (replaceVector xs i))

def locateVectorZ [RowChoice α] {n : ℕ} (xs : Option (Fields n α)) (i : Option ℤ)
    (use : Option α → (Option α → Option (Fields n α)) → Checked β) : Checked β :=
  withRowIndexZ i (some n) fun j => use (Tensor.getValue xs j) (replaceVector xs j)

/-- The outer lookup may still be partial when entering a nested row.
    Rebuild its length and accessor without binding the row a second time. -/
private def replaceRowAt [RowChoice α] (xs : Option (Row α)) (i : Option ℕ) (v : Option α) :
    Option (Row α) :=
  packMember (rowLength xs) (some fun j =>
    RowChoice.restrict (Functions.ltN.apply (some j) (rowLength xs))
      (RowChoice.select (eqZ (toInt (some j)) (toInt i)) v (lookupRow xs (some j))))

def locateRow [RowChoice α] (xs : Option (Row α)) (i : Option ℕ)
    (use : Option α → (Option α → Option (Row α)) → Checked β) : Checked β :=
  check (Functions.ltN.apply i (rowLength xs)) (use (lookupRow xs i) (replaceRowAt xs i))

def locateRowZ [RowChoice α] (xs : Option (Row α)) (i : Option ℤ)
    (use : Option α → (Option α → Option (Row α)) → Checked β) : Checked β :=
  withRowIndexZ i (rowLength xs) fun j => use (lookupRow xs j) (replaceRowAt xs j)

-- A nested write descends through partial lookups. Keep the open reads
-- in the same componentwise form as the binding evaluator before it
-- compares the loop bodies. Both rewrites hold for undefined rows too.
macro "psi_open_locations " program:ident : tactic => `(tactic| (
  conv_lhs => simp only [$program:ident, locateVector, locateVectorZ, locateRow, locateRowZ,
    replaceRowAt, ← readEntry_eq, ← readField_eq]))

end
end QSym.PSI
