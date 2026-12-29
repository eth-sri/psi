/- Natural-index unions carry the witness alongside the selected member.
   Like every other product in the PSI model, the last homogeneous group
   of fields is a finite function. -/
namespace QSym.PSI
noncomputable section

abbrev Packed (α : Type) := ℕ × Fields 1 α

def packMember (index : Option ℕ) (value : Option α) : Option (Packed α) :=
  consField index (fields 1 [value] rfl)

def unpackMember (x : Packed α) : α := x.2 ⟨0, of_decide_eq_true rfl⟩

/-- The runtime representation of a row whose length depends on a hidden
    index. Outside its length the lookup is undefined. -/
abbrev Row (α : Type) := ℕ × Fields 1 (ℕ → Option α)

def rowLength (x : Option (Row α)) : Option ℕ := x.map Prod.fst

def rowEntry (row : Row α) (i : ℕ) : Option α := row.2 ⟨0, of_decide_eq_true rfl⟩ i

def rowIndex (x : Option (Row α)) (i : Option ℕ) : Checked α :=
  check (Functions.ltN.apply i (rowLength x)) <|
    ok (x.bind fun row => i.bind (rowEntry row))

/-- Check the signed index before converting it to a natural for the
    partial lookup. A negative value must never alias position zero. -/
private def withRowIndexZ (i : Option ℤ) (length : Option ℕ) (use : Option ℕ → Checked α) : Checked α :=
  let real := toReal (toRat i)
  let index := Functions.floorN.apply real
  let valid := Value.and (Functions.leZ.apply (some 0) i) (Functions.isIntR.apply real)
  check (Value.and valid (Functions.ltN.apply index length)) (use index)

def rowIndexZ (x : Option (Row α)) (i : Option ℤ) : Checked α :=
  withRowIndexZ i (rowLength x) fun index =>
    ok (x.bind fun row => index.bind (rowEntry row))

/-- The range guard and the choice of an element both denote a conditional.
Both encodings keep conversion checks on the chosen branches. Numeric
branches use zero masks and Boolean branches use short-circuit tests. -/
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
      add (Value.mask p x) (Value.mask (Value.not p) y) = Binding.conditionalValue p x y :=
    (h _ _).trans (match p with
      | none => rfl
      | some false => Value.add_zero_left _
      | some true => Value.add_zero_right _)

private theorem totalAdd [Add α] (x y : Option α) :
    Function2.apply ⟨(· + ·), fun _ _ => True⟩ x y = Value.add x y :=
  match x, y with
  | none, _ => rfl
  | some _, none => rfl
  | some a, some b => Known.apply₂ ⟨(· + ·), fun _ _ => True⟩
      (rfl : some a = _) (rfl : some b = _) True.intro

instance : RowChoice ℕ := numericRow addN totalAdd
instance : RowChoice ℤ := numericRow addZ totalAdd
instance : RowChoice ℚ := numericRow addQ totalAdd
instance : RowChoice ℝ := numericRow addR (fun _ _ => rfl)

instance : RowChoice Bool where
  select p x y := Value.or (Value.and p x) (Value.and (Value.not p) y)
  select_eq p x _ :=
    match p, x with
    | none, _ => rfl
    | some false, _ => rfl
    | some true, none => rfl
    | some true, some false => rfl
    | some true, some true => rfl
  restrict p x := Binding.conditionalValue p x none
  restrict_eq _ _ := rfl

instance (priority := low) : RowChoice α where
  select := Binding.conditionalValue
  select_eq _ _ _ := rfl
  restrict_eq _ _ := rfl

def repeatRow [RowChoice α] (n : Option ℕ) (x : Option α) : Option (Row α) :=
  packMember n (some fun i => RowChoice.restrict (Functions.ltN.apply (some i) n) x)

/-- The checked array prelude tests the length before returning a constant
    lookup. All entries share the evaluation of the initializer. -/
def checkedArray [RowChoice α] (length : Option ℕ) (initial : Option α) : Checked (Row α) :=
  let integral := assign (realOfNat length) fun x =>
    sampleChecked (draw (ret (Functions.floorR.apply (some x)))) fun n =>
      ok (eqR (some x) (toReal (toRat (some n))))
  let valid := assign (Functions.leN.apply (bit (some false)) length) fun nonnegative =>
    sampleChecked integral fun exactLength => ok (Value.and (some nonnegative) (some exactLength))
  sampleChecked valid fun accepted => check (some accepted) (ok (repeatRow length initial))

/-- A write preserves the length and uses the old row at every other
    position. The address is checked before installing the new lookup. -/
private def replaceEntry [RowChoice α] (row : Row α) (index : Option ℕ) (value : Option α) :
    Option (Row α) :=
  packMember (some row.1) (some fun i =>
    RowChoice.restrict (Functions.ltN.apply (some i) (some row.1))
      (RowChoice.select (eqZ (toInt (some i)) (toInt index)) value (rowEntry row i)))

def writeRow [RowChoice α] (row : Row α) (index : Option ℕ) (value : Option α)
    (rest : Row α → Checked β) : Checked β :=
  check (Functions.ltN.apply index (some row.1)) (assign (replaceEntry row index value) rest)

def writeRowZ [RowChoice α] (row : Row α) (index : Option ℤ) (value : Option α)
    (rest : Row α → Checked β) : Checked β :=
  withRowIndexZ index (some row.1) fun i => assign (replaceEntry row i value) rest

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

def lookupRow (xs : Option (Row α)) (index : Option ℕ) : Option α :=
  xs.bind fun row => index.bind (rowEntry row)

/-- Inside a scan a lookup may still be undefined at an open index. Keep
    each following projection separate so that conversion can check it
    without deciding the bounds test. These operations are pointwise equal
    to the ordinary field, member and row accessors above. -/
def readField {n : ℕ} (xs : Option (Fields n α)) (i : ℕ) (_h : i < n) : Option α :=
  Tensor.getValue xs (some i)

theorem readField_eq {n : ℕ} (xs : Option (Fields n α)) (i : ℕ) (h : i < n) :
    readField xs i h = fieldAt xs i h :=
  match xs with
  | none => rfl
  | some row => dif_pos (e := fun _ => none) (t := fun p => some (row ⟨i,p⟩)) h

def readMember (x : Option (Packed α)) : Option α :=
  readField (x.map Prod.snd) 0 (of_decide_eq_true rfl)

theorem readMember_eq (x : Option (Packed α)) :
    readMember x = x.map unpackMember :=
  match x with
  | none => rfl
  | some _ => rfl

def readEntry (xs : Option (Row α)) (index : Option ℕ) : Option α :=
  (readMember xs).bind fun f => index.bind f

theorem readEntry_eq (xs : Option (Row α)) (index : Option ℕ) :
    readEntry xs index = lookupRow xs index :=
  match xs with
  | none => rfl
  | some _ => rfl

/-- Inspect the common prefix from left to right. Each step either decides
    at this entry or uses the comparison of the remaining entries. Reaching
    the end of either input falls back to comparing the lengths. -/
def comparePrefix (left right : Option ℕ) (endResult : Option Bool)
    (step : Option ℕ → Option Bool → Option Bool) : Option Bool :=
  let go := Recursion.fixedValue (some fun next => some fun remaining : ℕ =>
    let i := Functions.subN.apply left (some remaining)
    let more := Value.and (Functions.ltN.apply (some 0) (some remaining))
      (Functions.ltN.apply i right)
    RowChoice.select more
      (step i ((Functions.subN.apply (some remaining) (some 1)).bind next)) endResult)
  go.bind fun compare => left.bind compare

open Distribution

/-- A bounded iteration builds one more continuation on each visit.
    The state may contain functions (for example row lookups). The
    final continuation tests the exit, so count includes that visit. -/
private def finiteSteps (count : Option ℕ) (initial : Option σ)
    (body : (σ → Program α) → σ → Program α) : Program α :=
  let steps : Option (ℕ → Option (D (Closure σ α))) :=
    Recursion.fixedValue (some fun recCall => some fun fuel =>
      let stop := Value.not (nonzeroZ (toInt (some fuel)))
      let base := ret (closure fun _ => (reject : Program α))
      let prev := (Functions.subN.apply (some fuel) (some 1)).bind recCall
      let step := sample ⟨prev⟩ fun next =>
        ret (closure (body fun x => ⟨next x⟩))
      (branch stop base step).run)
  let first := steps.bind fun go => count.bind go
  sample ⟨first⟩ fun next => applyClosure (some next) initial

private def rangeSize (lo hi : Option ℤ) : Option ℕ :=
  Functions.floorN.apply (Functions.maxR.apply (some ((0 : ℤ) : ℝ)) (toReal (toRat (subZ hi lo))))

def naturalPosition (i : Option ℤ) := Functions.floorN.apply (toReal (toRat i))
def integerPosition (i : Option ℤ) := i

/-- In a dynamic comprehension the next position and the initialized
prefix form the state. The final visit returns the completed row. -/
private def collectEntries [RowChoice α] (size : Option ℕ)
    (step : Option ℕ → (α → Program β) → Program β)
    (finish : Option (Row α) → Program β) : Program β :=
  let initial := packMember (some 0) (repeatRow size (none : Option α))
  finiteSteps (addN size (some 1)) initial fun next state =>
    let i := some state.1
    let row := unpackMember state
    branch (Functions.ltN.apply i size)
      (step i fun value =>
        assign (packMember (addN i (some 1)) (replaceEntry row i (some value))) next)
      (finish (some row))

def collectRow [RowChoice α] (size : Option ℕ) (entry : Option ℕ → Option ι)
    (body : ι → Program α) : Program (Row α) :=
  collectEntries size (fun i => sample (assign (entry i) body)) ret

def collectRowChecked [RowChoice α] (size : Option ℕ) (entry : Option ℕ → Option ι)
    (body : ι → Checked α) : Checked (Row α) :=
  collectEntries size (fun i => sampleChecked (assign (entry i) body)) ok

def collectRange [RowChoice α] (lo hi : Option ℤ) (index : Option ℤ → Option ι)
    (body : ι → Program α) : Program (Row α) :=
  collectRow (rangeSize lo hi) (fun i => index (addZ lo (toInt (mulN (some 1) i)))) body

def collectRangeChecked [RowChoice α] (lo hi : Option ℤ) (index : Option ℤ → Option ι)
    (body : ι → Checked α) : Checked (Row α) :=
  collectRowChecked (rangeSize lo hi) (fun i => index (addZ lo (toInt (mulN (some 1) i)))) body

/-- Number of visits to a half-open range with a signed stride.
    The two cases use the distance measured in the direction of travel. -/
private def strideSize (lo hi step : Option ℤ) : Option ℕ :=
  let count (distance : Option ℤ) (width : Option ℤ) :=
    let quotient := divQ (toRat (subZ distance (some 1))) (toRat width)
    Functions.floorN.apply (Functions.maxR.apply (some ((0 : ℤ) : ℝ)) (toReal quotient))
  RowChoice.select (Functions.ltZ.apply (some 0) step)
    (count (addZ (subZ hi lo) step) step) (count (subZ (subZ lo hi) step) (negZ step))

def collectStride [RowChoice α] (lo hi step : Option ℤ) (index : Option ℤ → Option ι)
    (body : ι → Checked α) (use : Row α → Checked β) : Checked β :=
  let position := fun i => index (addZ lo (mulZ step (toInt i)))
  branch (Value.not (nonzeroZ step)) fault
    (sampleChecked (collectRowChecked (strideSize lo hi step) position body) use)

/-- A half-open range carrying a finite lookup uses the same bounded
    iteration as a comprehension. The counter is the current integer
    index and then the loop's ordinary state. -/
def forRows (lo hi : Option ℤ) (index : ℤ → ι)
    (body : ι → σ → (σ → Program α) → Program α)
    (initial : σ) (exit : σ → Program α) : Program α :=
  let ceil := fun x => mulZ (some (-1)) (Functions.floorR.apply (toReal (toRat (mulZ (some (-1)) x))))
  let first := ceil lo
  let size := rangeSize first (ceil hi)
  finiteSteps (addN size (some 1)) (consField first (some initial)) fun next state =>
    let i := some state.1
    branch (Functions.ltZ.apply i hi)
      (body (index state.1) state.2 fun after =>
        assign (consField (addZ i (some 1)) (some after)) next)
      (exit state.2)

/-- A compound assignment checks the address before evaluating its
    right operand. The update receives the previous cell and a write
    continuation so it never needs to evaluate the address again. -/
def modifyRow [RowChoice α] (row : Row α) (index : Option ℕ)
    (update : Option α → (Option α → Checked β) → Checked β)
    (rest : Row α → Checked β) : Checked β :=
  check (Functions.ltN.apply index (some row.1)) <|
    update (index.bind (rowEntry row)) fun value =>
      assign (replaceEntry row index value) rest

def modifyRowZ [RowChoice α] (row : Row α) (index : Option ℤ)
    (update : Option α → (Option α → Checked β) → Checked β)
    (rest : Row α → Checked β) : Checked β :=
  withRowIndexZ index (some row.1) fun i =>
    update (i.bind (rowEntry row)) fun value =>
      assign (replaceEntry row i value) rest

/-- A vector write evaluates each finite coordinate once and preserves the
    length. The value assigned and the checked address are shared. -/
private def replaceVector [RowChoice α] {n : ℕ} (xs : Option (Fields n α))
    (i : Option ℕ) (value : Option α) : Option (Fields n α) :=
  fields n (List.ofFn fun j : Fin n =>
    let test := if j.val = 0 then Value.not (nonzeroZ (toInt i))
                else eqZ (toInt i) (some j.val)
    RowChoice.select test value (Tensor.getValue xs (some j.val))) List.length_ofFn

/-- At each subscript, check the address before entering the child. The
    continuation rebuilds the enclosing vector from its original coordinates.
    An intermediate lookup stays partial until the outer write is complete. -/
def editVector [RowChoice α] {n : ℕ} (xs : Option (Fields n α)) (i : Option ℕ)
    (update : Option α → (Option α → Checked β) → Checked β)
    (store : Option (Fields n α) → Checked β) : Checked β :=
  check (Functions.ltN.apply i (some n)) <|
    update (Tensor.getValue xs i) (fun v => store (replaceVector xs i v))

def editVectorZ [RowChoice α] {n : ℕ} (xs : Option (Fields n α)) (i : Option ℤ)
    (update : Option α → (Option α → Checked β) → Checked β)
    (store : Option (Fields n α) → Checked β) : Checked β :=
  withRowIndexZ i (some n) fun j =>
    update (Tensor.getValue xs j) (fun v => store (replaceVector xs j v))

def modifyVector [RowChoice α] {n : ℕ} (xs : Fields n α) (i : Option ℕ)
    (update : Option α → (Option α → Checked β) → Checked β)
    (rest : Fields n α → Checked β) : Checked β :=
  editVector (some xs) i update (fun v => assign v rest)

def modifyVectorZ [RowChoice α] {n : ℕ} (xs : Fields n α) (i : Option ℤ)
    (update : Option α → (Option α → Checked β) → Checked β)
    (rest : Fields n α → Checked β) : Checked β :=
  editVectorZ (some xs) i update (fun v => assign v rest)

def writeVector [RowChoice α] {n : ℕ} (xs : Fields n α) (i : Option ℕ)
    (value : Option α) (rest : Fields n α → Checked β) : Checked β :=
  modifyVector xs i (fun _ write => write value) rest

def writeVectorZ [RowChoice α] {n : ℕ} (xs : Fields n α) (i : Option ℤ)
    (value : Option α) (rest : Fields n α → Checked β) : Checked β :=
  modifyVectorZ xs i (fun _ write => write value) rest

/-- The input file contributes exact rational cells. Preserve the original
row lengths even for ragged matrices. Fold every constant block before
interpreting its entries, just as in the balanced literal lookup. Compare
the data rather than the interpreted (possibly function-valued) rows. -/
private def csvLookup {ι : Type} [DecidableEq ι] [RowChoice α]
    (encode : ι → Option α) (i : ℕ) (xs : List ι) (start : ℕ) : ℕ → Option α
  | 0 => none
  | fuel + 1 =>
    match xs with
    | [] => none
    | x :: rest =>
      if rest.all (fun y => decide (y = x)) then encode x
      else
        let half := xs.length / 2
        RowChoice.select (Functions.ltN.apply (some i) (some (start + half)))
          (csvLookup encode i (xs.take half) start fuel)
          (csvLookup encode i (xs.drop half) (start + half) fuel)

private def csvRow {ι : Type} [DecidableEq ι] [RowChoice α]
    (encode : ι → Option α) (xs : List ι) : Option (Row α) :=
  packMember (some xs.length) (some fun i =>
    RowChoice.restrict (Functions.ltN.apply (some i) (some xs.length))
      (csvLookup encode i xs 0 xs.length))

def readCSV (_path : String) (cells : List ℚ) : Option (Row ℝ) :=
  csvRow (fun q => some (literalReal q)) cells

def readCSVMatrix (path : String) (rows : List (List ℚ)) : Option (Row (Row ℝ)) :=
  csvRow (readCSV path) rows

/-- Concatenation keeps the first lookup up to the split, then indexes
    the second one using its offset from the end of the first. -/
def concatRows [RowChoice α] (left right : Option (Row α)) : Option (Row α) :=
  let split := rowLength left
  let total := addN split (rowLength right)
  packMember total (some fun i =>
    RowChoice.restrict (Functions.ltN.apply (some i) total)
      (RowChoice.select (Functions.ltN.apply (some i) split)
        (readEntry left (some i)) (readEntry right (Functions.subN.apply (some i) split))))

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
    draw ⟨rangeValue (some p.1) (some fun i =>
      scaleValue (weight i) (diracValue (some i)))⟩

/-- Distribution-valued Categorical checks the input before inference.
    In particular an invalid row faults at the call, not inside the
    inferred distribution. -/
def categoricalLaw (probabilities : Option (Row ℝ)) : Checked (Law ℕ) :=
  assign probabilities fun p =>
  let weight (i : ℕ) := RowChoice.restrict (Functions.ltN.apply (some i) (some p.1)) (rowEntry p i)
  let total (f : Option ℝ → Option ℝ) := Summation.value norm (some fun i : ℕ =>
    RowChoice.select (Functions.ltN.apply (some i) (some p.1)) (f (weight i)) (realOfNat (some 0)))
  let negatives := total fun x => bitReal (Value.lt x (some ((0 : ℤ) : ℝ)))
  let valid := Value.and (Value.not (nonzeroR negatives)) (eqR (total id) (some ((1 : ℤ) : ℝ)))
  assign valid fun accepted => check (some accepted) <|
    inferLaw fun _ => draw ⟨rangeValue (some p.1) (some fun i =>
      scaleValue (weight i) (diracValue (some i)))⟩

end
end QSym.PSI
