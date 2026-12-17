namespace QSym.PSI
noncomputable section

structure IndexRange where
  first : ℤ
  stride : ℤ
  size : ℕ

/-- An integral PSI range aligns with its closed endpoint, or the integer
midpoint if both endpoints have the same inclusivity. The floor remainder
points in the direction of the step, including for a descending range. -/
def range (lo hi : ℤ) (step : ℤ := 1) (leftOpen := false) (rightOpen := true)
    (_nonzero : step ≠ 0 := by decide) : IndexRange :=
  let anchor := if leftOpen == rightOpen then (lo + hi).fdiv 2 else if leftOpen then hi else lo
  let offset := (anchor - lo).fmod step
  let first := lo + (if leftOpen && offset == 0 then step else offset)
  let width := (if 0 < step then hi - first else first - hi) + (if rightOpen then 0 else 1)
  ⟨first, step, (width.toNat + step.natAbs - 1) / step.natAbs⟩

/-- A fixed comprehension evaluates its body afresh at each position, in
order. The continuation carries the values, including any draws, into the
result vector. In particular an empty input never invokes the body. -/
private def visitFields (step : Option ι → (α → Program β) → Program β) :
    {n : ℕ} → (Fin n → Option ι) → (Fields n α → Program β) → Program β
  | 0, _, done => done Fin.elim0
  | _ + 1, entries, done => step (entries 0) fun value =>
      visitFields step (fun i => entries i.succ) fun tail => done (Fin.cases value tail)

def collectFields {n : ℕ} (entries : Fin n → Option ι) (body : ι → Program α) :
    Program (Fields n α) :=
  visitFields (fun x => sample (assign x body)) entries fun xs => ret (some xs)

def collectFieldsChecked {n : ℕ} (entries : Fin n → Option ι) (body : ι → Checked α) :
    Checked (Fields n α) :=
  visitFields (fun x => sampleChecked (assign x body)) entries fun xs => ok (some xs)

def rangeEntries (r : IndexRange) (index : ℤ → ι) (i : Fin r.size) : Option ι :=
  some (index (r.first + r.stride * (i.val : ℤ)))

def vectorEntries {n : ℕ} (xs : Option (Fields n ι)) (i : Fin n) : Option ι :=
  xs.map fun values => values i

end
end QSym.PSI
