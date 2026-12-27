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
      (RowChoice.select (eqZ (toInt (some j)) (toInt i)) v (readEntry xs (some j))))

/-- Convert a row in an open location without evaluating a lookup twice.
    The projection remains defined on exactly the same arguments. -/
def mapLocation [RowChoice β] (xs : Option (Row α)) (convert : Option α → Option β) :
    Option (Row β) :=
  packMember (rowLength xs) (some fun i =>
    RowChoice.restrict (Functions.ltN.apply (some i) (rowLength xs))
      (convert (readEntry xs (some i))))

theorem mapLocation_eq [RowChoice β] (xs : Option (Row α)) (convert : Option α → Option β) :
    mapLocation xs convert = mapRow xs convert :=
  match xs with
  | none => rfl
  | some _ => rfl
#qsym_check_axioms mapLocation_eq

/-- Bounds refer to the new storage, while a compound right operand
    still reads the original cell. Both use the evaluated subscript. -/
def locateRowAs [RowChoice β] (xs : Option (Row α)) (ys : Option (Row β)) (i : Option ℕ)
    (use : Option α → (Option β → Option (Row β)) → Checked γ) : Checked γ :=
  check (Functions.ltN.apply i (rowLength ys)) (use (readEntry xs i) (replaceRowAt ys i))

def locateRowAsZ [RowChoice β] (xs : Option (Row α)) (ys : Option (Row β)) (i : Option ℤ)
    (use : Option α → (Option β → Option (Row β)) → Checked γ) : Checked γ :=
  withRowIndexZ i (rowLength ys) fun j => use (readEntry xs j) (replaceRowAt ys j)

def locateRow [RowChoice α] (xs : Option (Row α)) (i : Option ℕ)
    (use : Option α → (Option α → Option (Row α)) → Checked β) : Checked β :=
  check (Functions.ltN.apply i (rowLength xs)) (use (readEntry xs i) (replaceRowAt xs i))

def locateRowZ [RowChoice α] (xs : Option (Row α)) (i : Option ℤ)
    (use : Option α → (Option α → Option (Row α)) → Checked β) : Checked β :=
  withRowIndexZ i (rowLength xs) fun j => use (readEntry xs j) (replaceRowAt xs j)

-- A nested write descends through partial lookups. Keep the open reads
-- in the same componentwise form as the binding evaluator before it
-- compares the loop bodies. Both rewrites hold for undefined rows too.
macro "psi_open_locations " program:ident : tactic => `(tactic| (
  conv_lhs => simp only [$program:ident, locateVector, locateVectorZ, locateRow, locateRowZ,
    replaceRowAt, ← readEntry_eq, ← readField_eq]))

end
end QSym.PSI
