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
    (_nonzero : step ≠ 0) : IndexRange :=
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

/-- Thread the signed PSI counter through a fixed number of visits.
Nested kernels can read the index even after entering their own loops.
As in `forCounter`, the initial position and the increments use the
ordinary partial arithmetic of the language. The static range supplies
the visit count and stride. Its lower bound is also retained as a PSI
expression to preserve the source conversion to the signed carrier. -/
private def forStepsPacked (pack : Option ℤ → Option σ → Option τ)
    (counter : τ → ℤ) (locals : τ → σ) (r : IndexRange) (lo : Option ℤ) (index : ℤ → ι)
    (body : ι → σ → (σ → Program α) → Program α)
    (init : Option σ) (exit : σ → Program α) : Program α :=
  let first := negZ (Functions.floorR.apply (toReal (toRat (negZ lo))))
  let go := Nat.rec (motive := fun _ => τ → Program α) (fun st => exit (locals st))
    (fun _ next st => body (index (counter st)) (locals st) (fun after =>
      assign (pack (addZ (some (counter st)) (some r.stride)) (some after)) next)) r.size
  assign (pack first init) go

def forSteps (r : IndexRange) (lo : Option ℤ) (index : ℤ → ι)
    (body : ι → σ → (σ → Program α) → Program α)
    (init : Option σ) (exit : σ → Program α) : Program α :=
  forStepsPacked consField Prod.fst Prod.snd
    r lo index body init exit

def forStepsInts {n : ℕ} (r : IndexRange) (lo : Option ℤ) (index : ℤ → ι)
    (body : ι → Fields n ℤ → (Fields n ℤ → Program α) → Program α)
    (init : Option (Fields n ℤ)) (exit : Fields n ℤ → Program α) : Program α :=
  forStepsPacked Tensor.consValue
    (fun state => state ⟨0, Nat.zero_lt_succ n⟩) (fun state j => state j.succ)
    r lo index body init exit

def forStepCounter (r : IndexRange) (lo : Option ℤ) (index : ℤ → ι)
    (body : ι → Program α → Program α) (exit : Program α) : Program α :=
  forStepsPacked (fun i _ => i) id (fun _ => ())
    r lo index (fun i _ next => body i (next ())) (some ()) (fun _ => exit)

end
end QSym.PSI
