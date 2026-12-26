namespace QSym.PSI
noncomputable section

/-- A pattern's residual row uses a natural offset and a checked width.
    Its partial lookup still reads the original row. -/
def rowSegment [RowChoice α] (xs : Option (Row α)) (first size : Option ℕ) : Option (Row α) :=
  packMember size (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) size)
    (readEntry xs (addN first (some i))))

end
end QSym.PSI
