namespace QSym.PSI
noncomputable section

/-- A half-open slice checks both bounds as signed integers before
    computing its natural length. Entries are read from the old row. -/
private def halfOpen [RowChoice α] (xs : Option (Row α)) (sizeZ lo hi : Option ℤ) : Checked (Row α) :=
  let nonnegative := Functions.leZ.apply (some 0) lo
  let ordered := Functions.leZ.apply lo hi
  let inBounds := Functions.leZ.apply hi sizeZ
  let first := naturalPosition lo
  let size := Functions.subN.apply (naturalPosition hi) first
  check (Value.and (Value.and nonnegative ordered) inBounds) <|
    ok (packMember size (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) size)
      (readEntry xs (addN first (some i)))))

def checkedSlice [RowChoice α] (xs : Option (Row α)) (lo hi : Option ℤ) : Checked (Row α) :=
  halfOpen xs (toInt (rowLength xs)) lo hi

/-- A fixed vector carries its size in the type. Convert entries only
    within the selected slice and leave the original vector unchanged. -/
def checkedVectorSlice [RowChoice β] {n : ℕ} (xs : Option (Fields n α))
    (convert : Option α → Option β) (lo hi : Option ℤ) : Checked (Row β) :=
  halfOpen (vectorRow xs convert) (some n) lo hi

end
end QSym.PSI
