namespace QSym.PSI
noncomputable section

/-- A half-open slice checks both bounds as signed integers before
    computing its natural length. Entries are read from the old row. -/
private def halfOpen (sizeZ lo hi : Option ℤ) (k : Option ℕ → Option ℕ → Checked β) : Checked β :=
  let nonnegative := Functions.leZ.apply (some 0) lo
  let ordered := Functions.leZ.apply lo hi
  let inBounds := Functions.leZ.apply hi sizeZ
  let first := naturalPosition lo
  let size := Functions.subN.apply (naturalPosition hi) first
  check (Value.and (Value.and nonnegative ordered) inBounds) (k first size)

/-- The length of a slice has the same domain as the slice. No lookup
    is needed, even for rows with partially defined entries. -/
def sliceLength (sizeZ lo hi : Option ℤ) : Checked ℕ :=
  halfOpen sizeZ lo hi fun _ size => ok size

private def sliceRow [RowChoice α] (xs : Option (Row α)) (sizeZ lo hi : Option ℤ) : Checked (Row α) :=
  halfOpen sizeZ lo hi fun first size =>
    ok (packMember size (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) size)
      (readEntry xs (addN first (some i)))))

def checkedSlice [RowChoice α] (xs : Option (Row α)) (lo hi : Option ℤ) : Checked (Row α) :=
  sliceRow xs (toInt (rowLength xs)) lo hi

/-- A known result width permits direct projections into a fixed vector
    after checking the same half-open slice bounds. -/
def checkedFieldsSlice (n : ℕ) (xs : Option (Row α)) (lo hi : Option ℤ) : Checked (Fields n α) :=
  halfOpen (toInt (rowLength xs)) lo hi fun first _ =>
    ok (fields n ((List.range n).map fun i => readEntry xs (addN first (some i))) ((List.length_map _).trans List.length_range))

/-- A fixed vector carries its size in the type. Convert entries only
    within the selected slice and leave the original vector unchanged. -/
def checkedVectorSlice [RowChoice β] {n : ℕ} (xs : Option (Fields n α))
    (convert : Option α → Option β) (lo hi : Option ℤ) : Checked (Row β) :=
  sliceRow (vectorRow xs convert) (some n) lo hi

end
end QSym.PSI
