/- Natural-index unions carry the witness alongside the selected member.
   Like every other product in the PSI model, the last homogeneous group
   of fields is a finite function. -/
namespace QSym.PSI
noncomputable section

abbrev Packed (α : Type) := ℕ × Fields 1 α

def packMember (index : Option ℕ) (value : Option α) : Option (Packed α) :=
  consField index (fields 1 [value])

def unpackMember (x : Packed α) : α := x.2 ⟨0, by decide⟩

/-- The runtime representation of a row whose length depends on a hidden
    index. Outside its length the lookup is undefined. -/
abbrev Row (α : Type) := ℕ × Fields 1 (ℕ → Option α)

def rowLength (x : Option (Row α)) : Option ℕ := x.map Prod.fst

def rowEntry (row : Row α) (i : ℕ) : Option α := row.2 ⟨0, by decide⟩ i

def rowIndex (x : Option (Row α)) (i : Option ℕ) : Checked α :=
  check (Functions.ltN.apply i (rowLength x)) <|
    ok (x.bind fun row => i.bind (rowEntry row))

/-- The range guard and the choice of an element both denote a conditional.
The two encodings below keep the checks by definitional equality, including
when a numeric branch is masked by zero or a Boolean test short-circuits. -/
class RowChoice (α : Type) where
  select : Option Bool → Option α → Option α → Option α
  select_eq : ∀ p x y, select p x y = Binding.conditionalValue p x y
  restrict : Option Bool → Option α → Option α := fun p x => select p x none
  restrict_eq : ∀ p x, restrict p x = Binding.conditionalValue p x none

private def numericRow [AddZeroClass α] (add : Option α → Option α → Option α)
    (h : ∀ x y, add x y = Value.add x y) : RowChoice α where
  select p x y := add (Value.mask p x) (Value.mask (Value.not p) y)
  select_eq := correct
  restrict_eq p x := correct p x none
where
  correct (p : Option Bool) (x y : Option α) :
      add (Value.mask p x) (Value.mask (Value.not p) y) = Binding.conditionalValue p x y := by
    rw [h]
    rcases p with _ | (_ | _)
    · rfl
    · exact Value.add_zero_left _
    · exact Value.add_zero_right _

instance : RowChoice ℕ := numericRow addN (by
  rintro (_|_) (_|_) <;> simp [addN, Function2.apply, Functions.addN, Value.add])
instance : RowChoice ℤ := numericRow addZ (by
  rintro (_|_) (_|_) <;> simp [addZ, Function2.apply, Functions.addZ, Value.add])
instance : RowChoice ℚ := numericRow addQ (by
  rintro (_|_) (_|_) <;> simp [addQ, Function2.apply, Functions.addQ, Value.add])
instance : RowChoice ℝ := numericRow addR (fun _ _ => rfl)

instance : RowChoice Bool where
  select p x y := Value.or (Value.and p x) (Value.and (Value.not p) y)
  select_eq p x y := by
    rcases p with _ | (_ | _) <;> rcases x with _ | (_ | _) <;> rfl
  restrict p x := Binding.conditionalValue p x none
  restrict_eq _ _ := rfl

instance (priority := low) : RowChoice α where
  select := Binding.conditionalValue
  select_eq _ _ _ := rfl
  restrict_eq _ _ := rfl

def repeatRow [RowChoice α] (n : Option ℕ) (x : Option α) : Option (Row α) :=
  packMember n (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) n) x)

private def element [RowChoice α] (i j : ℕ) : List (Option α) → Option α
  | [] => none
  | [x] => x
  | x :: xs =>
    let test := if j = 0 then Value.not (nonzeroZ (toInt (some i)))
                else eqZ (toInt (some i)) (some j)
    RowChoice.select test x (element i (j + 1) xs)

def rowLiteral [RowChoice α] (xs : List (Option α)) : Option (Row α) :=
  packMember (some xs.length) (some fun i =>
    RowChoice.restrict (Functions.ltN.apply (some i) (some xs.length)) (element i 0 xs))

/-- Array coercions evaluate the source once and widen the selected value.
    A lookup past the end of the source remains undefined. -/
def vectorRow [RowChoice β] {n : ℕ} (xs : Option (Fields n α))
    (convert : Option α → Option β) : Option (Row β) :=
  packMember (some n) (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) (some n))
    (convert (Tensor.getValue xs (some i))))

def mapRow [RowChoice β] (xs : Option (Row α))
    (convert : Option α → Option β) : Option (Row β) :=
  packMember (rowLength xs) (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) (rowLength xs))
    (convert (xs.bind fun x => rowEntry x i)))

def vectorIndex {n : ℕ} (xs : Option (Fields n α)) (i : Option ℕ) : Checked α :=
  check (Functions.ltN.apply i (some n)) (ok (Tensor.getValue xs i))

def vectorIndexZ {n : ℕ} (xs : Option (Fields n α)) (i : Option ℤ) : Checked α :=
  let real := toReal (toRat i)
  let index := Functions.floorN.apply real
  let valid := Value.and (Functions.leZ.apply (some 0) i) (Functions.isIntR.apply real)
  check (Value.and valid (Functions.ltN.apply index (some n))) (ok (Tensor.getValue xs index))

open Distribution

/-- The prelude checks the number of negative entries and the total mass.
    It returns the index of a draw, including the zero-weight alternatives. -/
def categorical (probabilities : Option (Row ℝ)) : Checked ℕ :=
  assign probabilities fun p =>
  let weight (i : ℕ) := RowChoice.restrict (Functions.ltN.apply (some i) (some p.1)) (rowEntry p i)
  let total (f : Option ℝ → Option ℝ) := Summation.value norm (some fun i : ℕ =>
    RowChoice.select (Functions.ltN.apply (some i) (some p.1)) (f (weight i)) (realOfNat (some 0)))
  let negatives := total fun x => bitReal (Value.lt x (some ((0 : ℤ) : ℝ)))
  let valid := Value.and (Value.not (nonzeroR negatives)) (eqR (total id) (some ((1 : ℤ) : ℝ)))
  assign valid fun accepted => check (some accepted) <|
    draw ⟨sumNatValue (some fun i =>
      Binding.conditionalValue (Functions.ltN.apply (some i) (some p.1))
        (scaleValue (weight i) (diracValue (some i))) zeroValue)⟩

end
end QSym.PSI
