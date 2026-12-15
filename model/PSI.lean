import QSym

/-! A shallow embedding of the checked, call-by-value PSI core. The source
    program is a Lean expression in these operations. There is no qsym syntax
    tree, source optimizer, or rule for recognizing a whole program here.
    Partial arithmetic, distributions and the interpretation of recursion are
    shared mathematical objects. An undefined computation is distinct from
    rejection (a defined zero measure). -/
namespace QSym.PSI
open Distribution
noncomputable section

structure Program (α : Type) where
  run : Option (D α)

def ret (x : Option α) : Program α := ⟨diracValue x⟩
def reject : Program α := ⟨zeroValue⟩

/-- Fixed vectors and homogeneous tuples are finite functions. A mixed
    tuple is a product ending in a homogeneous suffix. Forming a tuple
    requires every field to be defined, even if only one is read. -/
abbrev Fields (n : ℕ) (α : Type) := Fin n → α

private def fieldValues {α : Type} : (xs : List (Option α)) → Option (Fields xs.length α)
  | [] => some Fin.elim0
  | x :: xs => x.bind fun v => (fieldValues xs).map fun vs => Fin.cases v vs

-- Keep the result type independent of local variables occurring in xs.
def fields (n : ℕ) (xs : List (Option α)) (h : xs.length = n := by rfl) : Option (Fields n α) :=
  h ▸ fieldValues xs

def consField (x : Option α) (xs : Option β) : Option (α × β) :=
  x.bind fun v => xs.map fun vs => (v, vs)

def fieldAt {n : ℕ} (xs : Option (Fields n α)) (i : ℕ) (h : i < n := by decide) : Option α :=
  xs.map fun vs => vs ⟨i, h⟩

/-- A variable denotes a value, not another copy of the computation that produced it. -/
def sample (d : Program α) (rest : α → Program β) : Program β :=
  ⟨bindValue d.run (some fun x => (rest x).run)⟩

/-- A real result retains the original continuous parameter charts. -/
def sampleReal (d : Program α) (rest : α → Program ℝ) : Program ℝ :=
  ⟨GraphFibre.realBindValue d.run (some fun x => (rest x).run)⟩

def assign (x : Option α) (rest : α → Program β) : Program β :=
  ⟨x.bind fun v => (rest v).run⟩

/-- The expression of a strict local binding, also used for implicit
    temporaries introduced by the type checker. -/
def evaluated (x : Option α) : Program α := assign x fun v => ret (some v)

def branch (p : Option Bool) (yes no : Program α) : Program α :=
  ⟨Binding.conditionalValue p yes.run no.run⟩

/-- A literal test can make the continuation unreachable, even when that
continuation would have required error markers. Prove the actual test in
Lean and allow an arbitrary interpretation of the unused arm. -/
def literalBranch (p : Option Bool) (taken : Bool) (live : Program α)
    (_h : p = some taken := by decide) : Program α := live

theorem literalBranch_eq (p : Option Bool) (taken : Bool) (live dead : Program α)
    (h : p = some taken) :
    literalBranch p taken live h =
      (if taken then branch p live dead else branch p dead live) := by
  subst p
  cases live
  cases taken <;> rfl

def verifyTrue (p : Option Bool) (rest : Program α) (_h : p = some true := by decide) := rest

def observe (p : Option Bool) (rest : Program α) : Program α :=
  branch p rest reject

def literalReal (q : ℚ) : ℝ := if q.den = 1 then (q.num : ℝ) else (q : ℝ)

/-- A Bernoulli trial, including both endpoints. Keep the zero-weight branch,
    since a subsequent partial operation can observe its definedness. -/
def flip (q : ℚ) (_valid : 0 ≤ q ∧ q ≤ 1 := by decide) : Program Bool :=
  let p := literalReal q
  let negative := ((-1 : ℤ) : ℝ) * p
  ⟨some (.add (.scale (((1 : ℤ) : ℝ) + negative) (.dirac false))
              (.scale p (.dirac true)))⟩

/-- Checked PSI uses a second layer of outcomes. A Dirac marker represents a
    return, an empty marker represents a fault, and no marker represents rejection. -/
abbrev Checked (α : Type) := Program (D α)
def ok (value : Option α) : Checked α := ret (diracValue value)
def fault : Checked α := ret zeroValue
def evaluatedChecked (x : Option α) : Checked α := assign x fun v => ok (some v)
def check (p : Option Bool) (rest : Checked α) : Checked α := branch p rest fault
def draw (d : Program α) : Checked α := sample d fun x => ok (some x)
def sampleChecked (d : Checked α) (rest : α → Checked β) : Checked β :=
  sample d fun marker =>
    branch (Value.not (Value.nonzero (massValue (some marker)))) fault
      (sample ⟨some marker⟩ rest)
def successes (d : Checked α) : Program α := ⟨bindValue d.run (some some)⟩
def successesReal (d : Checked ℝ) : Program ℝ := ⟨GraphFibre.realBindValue d.run (some some)⟩

def bit (v : Option Bool) : Option ℕ := Value.mask v (some 1)
def bitReal (v : Option Bool) : Option ℝ := Value.mask v (some ((1 : ℤ) : ℝ))
def toInt := Functions.castNZ.apply
def toRat := Functions.castZQ.apply
def toReal := Functions.castQR.apply
def realOfNat (x : Option ℕ) := toReal (toRat (toInt x))
def addN := Functions.addN.apply
def addZ := Functions.addZ.apply
def addQ := Functions.addQ.apply
def addR := Value.add (α := ℝ)
def mulN := Functions.mulN.apply
def mulZ := Functions.mulZ.apply
def mulQ := Functions.mulQ.apply
def mulR := Value.mul (α := ℝ)
def negZ (x : Option ℤ) := mulZ (some (-1)) x
def negQ (x : Option ℚ) := mulQ (some (-1)) x
def negR (x : Option ℝ) := mulR (some ((-1 : ℤ) : ℝ)) x
def subZ (x y : Option ℤ) := addZ x (mulZ (some (-1)) y)
def subQ (x y : Option ℚ) := addQ x (mulQ (some (-1)) y)
def subR (x y : Option ℝ) := addR x (mulR (some ((-1 : ℤ) : ℝ)) y)
def divQ (x y : Option ℚ) := mulQ x (Functions.invQ.apply y)
def divR (x y : Option ℝ) := mulR x (Value.inv y)
def nonzeroN := Functions.nonzeroN.apply
def nonzeroZ := Functions.nonzeroZ.apply
def nonzeroQ := Functions.nonzeroQ.apply
def nonzeroR := Value.nonzero (α := ℝ)
def mulB (x y : Option Bool) := nonzeroZ (toInt (mulN (bit x) (bit y)))
def eqZ (x y : Option ℤ) := Value.not (nonzeroZ (subZ x y))
def eqQ (x y : Option ℚ) := Value.not (nonzeroQ (subQ x y))
def eqR (x y : Option ℝ) := Value.not (nonzeroR (subR x y))

/-- A run-time probability is evaluated once. The checked prelude asserts
    both bounds before sampling, even if the caller discards the bit. -/
def coin (p : Option ℝ) : Program Bool :=
  ⟨addValue (scaleValue (subR (some ((1 : ℤ) : ℝ)) p) (diracValue (some false)))
    (scaleValue p (diracValue (some true)))⟩

def checkedFlip (probability : Option ℝ) : Checked Bool :=
  assign probability fun p =>
  let valid := assign (Value.le (realOfNat (bit (some false))) (some p)) fun lower =>
    assign (Value.le (some p) (realOfNat (bit (some true)))) fun upper =>
    ok (Value.and (some lower) (some upper))
  sampleChecked valid fun accepted => check (some accepted) (draw (coin (some p)))

/-- The real logarithm in the checked prelude first asserts strict
    positivity and then evaluates the primitive on its admissible domain. -/
def checkedLog (value : Option ℝ) : Checked ℝ :=
  assign value fun x =>
  assign (Value.lt (realOfNat (bit (some false))) (some x)) fun positive =>
  check (some positive) (draw (ret (Functions.logR.apply (some x))))

/-- The Poisson sampler checks the rate, then chooses a natural count.
    Its factorial is Γ(n+1), evaluated as a partial operation. -/
def poisson (rate : Option ℝ) : Checked ℕ :=
  assign rate fun r =>
  assign (Value.le (realOfNat (bit (some false))) (some r)) fun valid =>
  check (some valid) <| draw ⟨sumNatValue (some fun n =>
    let numerator := mulR (Functions.expR.apply (negR (some r)))
      (Functions.powRN.apply (some r) (some n))
    let factorial := Functions.gammaR.apply (realOfNat (addN (some 1) (some n)))
    scaleValue (divR numerator factorial) (diracValue (some n)))⟩

/-- Number of failures before the first success. The checked prelude
    evaluates its probability once and requires 0 < p ≤ 1. -/
def geometric (probability : Option ℝ) : Checked ℕ :=
  assign probability fun p =>
  let valid := assign (Value.lt (realOfNat (bit (some false))) (some p)) fun positive =>
    assign (Value.le (some p) (realOfNat (bit (some true)))) fun bounded =>
    ok (Value.and (some positive) (some bounded))
  sampleChecked valid fun accepted => check (some accepted) <|
    draw ⟨sumNatValue (some fun n =>
      let failure := subR (some ((1 : ℤ) : ℝ)) (some p)
      scaleValue (mulR (some p) (Functions.powRN.apply failure (some n))) (diracValue (some n)))⟩

/-- The discrete uniform prelude evaluates the size of the interval, checks
    it is nonempty, then samples a counting measure restricted to that same
    interval. The endpoints and every comparison remain in the model. -/
def uniformInt (lo hi : Option ℝ) : Checked ℤ :=
  assign (fields 2 [lo,hi]) fun endpoints =>
  let lo := fieldAt (some endpoints) 0
  let hi := fieldAt (some endpoints) 1
  let asReal (i : Option ℤ) := toReal (toRat i)
  let width := addZ (subZ (Functions.floorR.apply hi) (Functions.ceilR.apply lo)) (some 1)
  let size := Functions.maxR.apply (some ((0 : ℤ) : ℝ)) (asReal width)
  let nonempty := sampleChecked (draw (ret size)) fun n =>
    ok (nonzeroR (subR (some n) (realOfNat (bit (some false)))))
  sampleChecked nonempty fun valid => check (some valid) <|
    draw ⟨scaleValue (divR (some ((1 : ℤ) : ℝ)) size)
      (sumValue (some fun i =>
        let x := asReal (some i)
        (branch (Value.and (Value.le lo x) (Value.le x hi)) (ret (some i)) reject).run))⟩

-- Keep arithmetic recognizable even when the carrier changes at a cast.
scoped infixl:65 " +ₙ " => addN
scoped infixl:65 " +ᵣ " => addR
scoped infixl:70 " *ₙ " => mulN
scoped infixl:70 " *ᵣ " => mulR

/-- Terminal PSI queries integrate over the joint distribution at the query
    point. The outer computation still accounts for the paths reaching it. -/
def marginal (d : Program α) : Program (D α) :=
  sample d fun _ => ret (d.run.bind fun m =>
    scaleValue (Value.mul (some ((1 : ℤ) : ℝ)) (Value.inv (massValue (some m)))) (some m))

def mean (d : Program ℝ) : Option ℝ :=
  d.run.bind fun m =>
    Value.mul (massValue (weightValue (some some) (some m))) (Value.inv (massValue (some m)))

def expectation (d : Program α) (convert : Option α → Option ℝ) : Program ℝ :=
  sampleReal d fun _ => ret (mean (sampleReal d fun x => ret (convert (some x))))

def expectationReal (d : Program ℝ) : Program ℝ :=
  sampleReal d fun _ => ret (mean d)

/-- A checked expectation averages only successful outcomes of the joint
    distribution. Executing the argument in the caller still propagates
    its failures, rejections and nontermination. -/
def checkedMean (joint : Checked ℝ) : Option ℝ :=
  joint.run.bind fun markers =>
    let d := (successesReal ⟨some markers⟩).run
    divR (massValue (weightValue (some some) d)) (massValue d)

def expectationChecked (d : Checked α) (convert : Option α → Option ℝ) : Checked ℝ :=
  sampleChecked d fun _ => ok (checkedMean (sampleChecked d fun x => ok (convert (some x))))

def expectationCheckedReal (d : Checked ℝ) : Checked ℝ :=
  sampleChecked d fun _ => ok (checkedMean d)

/-- A scope reaching a terminal expectation has two interpretations.
First take the distribution of the argument over all visits. Then return
its mean on each actual visit, retaining the effects of evaluating the
argument. Both interpretations execute the same source prefix. -/
def expectationAt (scope : (Program ℝ → (Program ℝ → Program ℝ) → Program ℝ) → Program ℝ) : Program ℝ :=
  let joint := scope fun argument _ => argument
  scope fun _ evaluate => evaluate (ret (mean joint))

def expectationAtChecked (scope : (Checked ℝ → (Checked ℝ → Checked ℝ) → Checked ℝ) → Checked ℝ) : Checked ℝ :=
  let joint := scope fun argument _ => argument
  scope fun _ evaluate => evaluate (ok (checkedMean joint))

end
end QSym.PSI
