/- A recursive record is observed at finite paths. An empty path returns the
   root label. A nonempty path first chooses a child, then observes it at the
   remaining path. A missing label or an invalid edge stays undefined. -/
namespace QSym.PSI
noncomputable section

def recordObserve (observer : Option (Row σ → Option α)) (path : Option (Row σ)) : Option α :=
  observer.bind fun f => path.bind f

def recordChildren [RowChoice α] (n : Option ℕ) (child : ℕ → Option α) : Option (Row α) :=
  packMember n (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) n) (child i))

def recordObserver [RowChoice σ] [RowChoice α] (root : Option α)
    (child : σ → Option (Row σ) → Option α) : Option (Row σ → Option α) :=
  some fun path =>
    let tail := recordChildren (Functions.subN.apply (some path.1) (some 1)) fun i =>
      readEntry (some path) (addN (some 1) (some i))
    RowChoice.select (Value.not (nonzeroZ (toInt (some path.1)))) root
      ((readEntry (some path) (some 0)).bind fun step => child step tail)

/-- Projecting a child prefixes its edge to every later observation. -/
def recordSubtree [RowChoice σ] (observer : Option (Row σ → Option α)) (step : Option σ) :
    Option (Row σ → Option α) :=
  some fun path =>
    let full := recordChildren (addN (some 1) (some path.1)) fun i =>
      RowChoice.select (Value.not (nonzeroZ (toInt (some i)))) step
        (readEntry (some path) (Functions.subN.apply (some i) (some 1)))
    recordObserve observer full

end
end QSym.PSI
