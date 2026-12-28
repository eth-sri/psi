/- The coordinate written in the brackets of a sym point is a map
   *from* the output. Pulling back a Dirac along a translation or
   reflection needs no density correction. Other maps are not axes. -/
namespace QSym.PSI.Sym
noncomputable section

/-- Read a point in its written coordinate. The witness in
    RealAxis.preimage identifies its graph with the forward expression. -/
def pull (point : Option ℝ) (a : RealAxis) : Option ℝ :=
  (RealAxis.preimage point a).val

theorem pull_spec (p : Option ℝ) (a : RealAxis) (x : ℝ) :
    pull p a = some x ↔ ∃ y, p = some y ∧ RealAxis.forward (some x) a = some y :=
  (RealAxis.preimage p a).property x

/-- A literal kernel is an unnormalized program. Bracket weights are
    evaluated at the drawn value. Scaling a complete row remains strict. -/
def lebesgue : Program ℝ := ⟨Distribution.lebesgueValue⟩

/-- Map a Lebesgue coordinate into a row on the indicated domain. -/
def restricted (p : ℝ → Option Bool) (f : ℝ → Option α) : Program α :=
  ⟨Distribution.pushforwardOnValue (some p) (some f)⟩

def plus (p q : Program α) : Program α := ⟨Distribution.addValue p.run q.run⟩

def scale (w : Option ℝ) (p : Program α) : Program α := ⟨Distribution.scaleValue w p.run⟩

def weight (p : Program ℝ) (f : ℝ → Option ℝ) : Program ℝ :=
  ⟨Distribution.weightValue (some f) p.run⟩

def domain (test : Option Bool) (d : Program α) : Program α :=
  ⟨Binding.guardValue test d.run⟩

/-- The legacy literal language zero-extends short numeric tuples.
    For other indices domain checks are strict except under a mask. -/
def accessible (n i : Option ℕ) : Option Bool :=
  Value.or (Functions.ltN.apply i n) (Functions.ltN.apply n (some 32))

def entry [RowChoice α] (zero : Option α) (xs : Option (Row α)) (i : Option ℕ) : Option α :=
  RowChoice.select (Functions.ltN.apply i (rowLength xs)) (lookupRow xs i) zero

def tabulate [RowChoice α] (n : Option ℕ) (f : ℕ → Option α) : Option (Row α) :=
  packMember n (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) n) (f i))

def sum (n : Option ℕ) (body : ℕ → Option ℝ) : Option ℝ :=
  Summation.value norm (some fun i : ℕ => Value.mask (Functions.ltN.apply (some i) n) (body i))

def all (n : Option ℕ) (p : ℕ → Option Bool) : Option Bool :=
  Value.not (nonzeroR (sum n fun i => bitReal (Value.not (p i))))

end
end QSym.PSI.Sym
