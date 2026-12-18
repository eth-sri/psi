namespace QSym.PSI
noncomputable section

/-- Coercing a heterogeneous tuple to a row widens each component before
    selecting it. The last case of `element` is the default, so supply
    an explicit undefined default after the tuple's final index. -/
def tupleRow [RowChoice α] (xs : List (Option α)) : Option (Row α) :=
  packMember (some xs.length) (some fun i =>
    RowChoice.restrict (Functions.ltN.apply (some i) (some xs.length)) (element i 0 (xs ++ [none])))

end
end QSym.PSI
