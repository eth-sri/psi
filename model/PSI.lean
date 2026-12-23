import QSym

/-! A shallow embedding of the checked, strict PSI core. The source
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
def fields (n : ℕ) (xs : List (Option α)) (h : xs.length = n) : Option (Fields n α) :=
  h ▸ fieldValues xs

def consField (x : Option α) (xs : Option β) : Option (α × β) :=
  x.bind fun v => xs.map fun vs => (v, vs)

def fieldAt {n : ℕ} (xs : Option (Fields n α)) (i : ℕ) (h : i < n) : Option α :=
  xs.map fun vs => vs ⟨i, h⟩

/-- A variable denotes a value, not another copy of the computation that produced it. -/
def sample (d : Program α) (rest : α → Program β) : Program β :=
  ⟨bindValue d.run (some fun x => (rest x).run)⟩

/-- A real result retains the original continuous parameter charts. -/
def sampleReal (d : Program α) (rest : α → Program ℝ) : Program ℝ :=
  ⟨GraphFibre.realBindValue d.run (some fun x => (rest x).run)⟩

def assign (x : Option α) (rest : α → Program β) : Program β :=
  ⟨x.bind fun v => (rest v).run⟩

/-- A PSI function captures its lexical environment. Forming the closure
    is a value operation. Each application evaluates its argument once
    and only then runs the probabilistic body. -/
abbrev Closure (α β : Type) := α → Option (D β)
abbrev CheckedClosure (α β : Type) := Closure α (D β)

def closure (body : α → Program β) : Option (Closure α β) :=
  some fun x => (body x).run

def applyClosure (f : Option (Closure α β)) (x : Option α) : Program β :=
  ⟨f.bind fun g => x.bind g⟩

/-- No successful continuation can receive a value of the empty type.
    The call producing it can still fail or reject in the surrounding program. -/
def fromEmpty (x : Option Empty) : Option α := x.bind fun _ => none

/-- The expression of a strict local binding, also used for implicit
    temporaries the type checker introduces. -/
def evaluated (x : Option α) : Program α := assign x fun v => ret (some v)

def branch (p : Option Bool) (yes no : Program α) : Program α :=
  ⟨Binding.conditionalValue p yes.run no.run⟩

/-- A literal test can make the continuation unreachable, even when that
continuation would have required error markers. Prove the actual test in
Lean and allow an arbitrary interpretation of the unused arm. -/
def literalBranch (p : Option Bool) (taken : Bool) (live : Program α)
    (_h : p = some taken) : Program α := live

theorem literalBranch_eq (p : Option Bool) (taken : Bool) (live dead : Program α)
    (h : p = some taken) :
    literalBranch p taken live h =
      (if taken then branch p live dead else branch p dead live) :=
  match taken, p, h with
  | false, _, rfl => rfl
  | true, _, rfl => rfl

def verifyTrue (p : Option Bool) (rest : Program α) (_h : p = some true) := rest

def observe (p : Option Bool) (rest : Program α) : Program α :=
  branch p rest reject

def literalReal (q : ℚ) : ℝ := if q.den = 1 then (q.num : ℝ) else (q : ℝ)

/-- A Bernoulli trial, including both endpoints. Keep the zero-weight branch,
    since a subsequent partial operation can observe its definedness. -/
private def coin (p : ℝ) : Program Bool :=
  let negative := ((-1 : ℤ) : ℝ) * p
  ⟨some (.add (.scale (((1 : ℤ) : ℝ) + negative) (.dirac false))
              (.scale p (.dirac true)))⟩

def flip (q : ℚ) (_valid : 0 ≤ q ∧ q ≤ 1) : Program Bool :=
  coin (literalReal q)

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

/-- PSI uses floor division for integer remainders, including for negative
    operands. Keep the difference signed until the result type is known. -/
def modZ (x y : Option ℤ) :=
  let quotient := Functions.floorR.apply (toReal (divQ (toRat x) (toRat y)))
  subZ x (mulZ quotient y)

def modN (x y : Option ℤ) :=
  Functions.floorN.apply (toReal (toRat (modZ x y)))

def divR (x y : Option ℝ) := mulR x (Value.inv y)
def nonzeroN := Functions.nonzeroN.apply
def nonzeroZ := Functions.nonzeroZ.apply
def nonzeroQ := Functions.nonzeroQ.apply
def nonzeroR := Value.nonzero (α := ℝ)
def mulB (x y : Option Bool) := nonzeroZ (toInt (mulN (bit x) (bit y)))
def eqZ (x y : Option ℤ) := Value.not (nonzeroZ (subZ x y))
def eqQ (x y : Option ℚ) := Value.not (nonzeroQ (subQ x y))
def eqR (x y : Option ℝ) := Value.not (nonzeroR (subR x y))

/-- A first-class PSI distribution carries both successful values and
    assertion failures. Rejection has no mass. Inference normalizes *all*
    the outcomes of one invocation, failing if the invocation has zero mass. -/
abbrev Law (α : Type) := D (D α)

def inferLaw (callback : Unit → Checked α) : Checked (Law α) :=
  assign (callback ()).run fun d =>
  assign (massValue (some d)) fun z =>
  check (nonzeroR (some z)) <|
    ok (scaleValue (divR (some ((1 : ℤ) : ℝ)) (some z)) (some d))

/-- As a first-class prelude value, infer is polymorphic in the result of
    its callback. A random choice of such functions precedes instantiation. -/
def inferFunction (α : Type) (f : CheckedClosure Unit α) : Checked (Law α) :=
  inferLaw fun _ => applyClosure (some f) (some ())

def selectFunction {φ : Type u} (condition : Option Bool) (yes no : φ)
    (use : φ → Program α) : Program α :=
  branch condition (use yes) (use no)

def errorPr (d : Option (Law α)) : Option ℝ :=
  massValue (weightValue (some fun marker =>
    bitReal (Value.not (nonzeroR (massValue (some marker))))) d)

/-- Sampling first reproduces the error probability of the law. In the
    other branch we draw from its conditional distribution of successes. -/
def sampleLawWith (project : Checked α → Program α) (law : Option (Law α)) : Checked α :=
  assign law fun d =>
  assign (errorPr (some d)) fun p =>
  let success := subR (some ((1 : ℤ) : ℝ)) (some p)
  let test := addValue (scaleValue success (diracValue (some true)))
                       (scaleValue (some p) (diracValue (some false)))
  sampleChecked (draw ⟨test⟩) fun valid =>
    check (some valid) <| draw ⟨scaleValue (divR (some ((1 : ℤ) : ℝ)) success)
      (project ⟨some d⟩).run⟩

/-- A generic function can sample a law before its carrier is known.
    Pass the projection at instantiation, so real-valued laws retain
    their continuous charts even inside polymorphic code. -/
class SuccessKernel (α : Type) where
  project : Checked α → Program α

instance (priority := low) (α : Type) : SuccessKernel α := ⟨successes⟩
instance : SuccessKernel ℝ := ⟨successesReal⟩

def sampleLaw [SuccessKernel α] (d : Option (Law α)) : Checked α :=
  sampleLawWith SuccessKernel.project d

/-- Widening a law casts its successful values while preserving failures. -/
def mapLaw (d : Option (Law α)) (f : Option α → Option β) : Option (Law β) :=
  d.bind fun m => (sampleChecked ⟨some m⟩ fun v => ok (f (some v))).run

/-- The prelude expectation of a first-class distribution is conditioned
    on success. It is undefined as a PSI result when every outcome fails. -/
def expectationLaw (law : Option (Law ℝ)) : Checked ℝ :=
  assign law fun d =>
  assign (errorPr (some d)) fun p =>
  assign (nonzeroR (subR (some p) (realOfNat (bit (some true))))) fun valid =>
  check (some valid) <|
    let values := (successesReal ⟨some d⟩).run
    ok (divR (massValue (weightValue (some some) values)) (subR (some ((1 : ℤ) : ℝ)) (some p)))

/-- Checked narrowing preserves the source domain. Taking the floor
    extracts the target value only when the input is already integral. -/
def integerOfReal (x : Option ℝ) : Checked ℤ :=
  check (Functions.isIntR.apply x) (ok (Functions.floorR.apply x))

def naturalOfReal (x : Option ℝ) : Checked ℕ :=
  check (Value.and (Functions.isIntR.apply x) (Value.le (some ((0 : ℤ) : ℝ)) x))
    (ok (Functions.floorN.apply x))

def naturalOfRat (x : Option ℚ) : Checked ℕ :=
  check (Value.and (Functions.isIntR.apply (toReal x)) (Functions.leQ.apply (some (0 / 1)) x))
    (ok (Functions.floorN.apply (toReal x)))

def naturalOfInt (x : Option ℤ) : Checked ℕ :=
  check (Value.and (some true) (Functions.leZ.apply (some 0) x))
    (ok (Functions.floorN.apply (toReal (toRat x))))

/-- The real logarithm in the checked prelude first asserts strict
    positivity and then evaluates the primitive on its admissible domain. -/
def checkedLog (value : Option ℝ) : Checked ℝ :=
  assign value fun x =>
  assign (Value.lt (realOfNat (bit (some false))) (some x)) fun positive =>
  check (some positive) (draw (ret (Functions.logR.apply (some x))))

/-- The Poisson sampler checks the rate, then chooses a natural count.
    Its factorial is a product over the natural indices below the count. -/
def poisson (rate : Option ℝ) : Checked ℕ :=
  assign rate fun r =>
  assign (Value.le (realOfNat (bit (some false))) (some r)) fun valid =>
  check (some valid) <| draw ⟨sumNatValue (some fun n =>
    let numerator := mulR (Functions.expR.apply (negR (some r)))
      (Functions.powRN.apply (some r) (some n))
    let factorial := realOfNat ((naturalProduct (fun j => addN (some 1) (some j))).bind (· n))
    scaleValue (divR numerator factorial) (diracValue (some n)))⟩

/-- Check an input probability once before constructing its sampler or
    its first-class law. For an upper-case Geometric, p = 0 is a valid
    parameter but the resulting law has zero mass, so inference fails. -/
private def withProbability (lower : Option ℝ → Option ℝ → Option Bool)
    (probability : Option ℝ) (k : ℝ → Checked α) : Checked α :=
  assign probability fun p =>
  let valid := assign (lower (realOfNat (bit (some false))) (some p)) fun positive =>
    assign (Value.le (some p) (realOfNat (bit (some true)))) fun bounded =>
    ok (Value.and (some positive) (some bounded))
  sampleChecked valid fun accepted => check (some accepted) (k p)

def uncheckedFlip (p : Option ℝ) : Program Bool := assign p coin

def checkedFlip (p : Option ℝ) : Checked Bool :=
  withProbability Value.le p fun x => draw (coin x)

private def failureCount (p : ℝ) : Program ℕ :=
  ⟨sumNatValue (some fun n =>
    let failure := subR (some ((1 : ℤ) : ℝ)) (some p)
    scaleValue (mulR (some p) (Functions.powRN.apply failure (some n))) (diracValue (some n)))⟩

def geometric (probability : Option ℝ) : Checked ℕ :=
  withProbability Value.lt probability fun p => draw (failureCount p)

def geometricLaw (probability : Option ℝ) : Checked (Law ℕ) :=
  withProbability Value.le probability fun p => inferLaw fun _ => draw (failureCount p)

def flipLaw (probability : Option ℝ) : Checked (Law Bool) :=
  withProbability Value.le probability fun p => inferLaw fun _ => draw (coin p)

/-- Binomial counts. As in the prelude, n is a real parameter, checked
    for nonnegativity and integrality before the draw. -/
def binomial (size probability : Option ℝ) : Checked ℕ :=
  assign (fields 2 [size, probability] rfl) fun args =>
  let n := fieldAt (some args) 0 (of_decide_eq_true rfl)
  let p := fieldAt (some args) 1 (of_decide_eq_true rfl)
  let probabilityOK := assign (Value.le (realOfNat (bit (some false))) p) fun lower =>
    assign (Value.le p (realOfNat (bit (some true)))) fun upper =>
    ok (Value.and (some lower) (some upper))
  let nonnegative := sampleChecked probabilityOK fun valid =>
    assign (Value.le (realOfNat (bit (some false))) n) fun lower =>
    ok (Value.and (some valid) (some lower))
  let integral := sampleChecked (draw (ret (Functions.floorR.apply n))) fun k =>
    ok (eqR n (toReal (toRat (some k))))
  let valid := sampleChecked nonnegative fun bounds =>
    sampleChecked integral fun whole => ok (Value.and (some bounds) (some whole))
  sampleChecked valid fun accepted => check (some accepted) <|
    draw ⟨rangeValue (addN (Functions.floorN.apply n) (some 1)) (some fun i =>
      let one := some ((1 : ℤ) : ℝ)
      let remaining := Functions.subN.apply (Functions.floorN.apply n) (some i)
      let choose := realOfNat (Binding.chooseValue (Functions.floorN.apply n) (some i))
      let weight := mulR (mulR choose (Functions.powRN.apply p (some i)))
        (Functions.powRN.apply (subR one p) remaining)
      scaleValue weight (diracValue (some i)))⟩

/-- A real product uses the same integer literal for the empty product
    as the PSI translation. The cast matters for definitional equality. -/
private def productFrom (g : ℕ → Option ℝ) (one : ℝ) : Option (ℕ → Option ℝ) :=
  Recursion.fixedValue (some fun (f : ℕ → Option ℝ) => some fun k =>
    let pred := Functions.subN.apply (some k) (some 1)
    Binding.conditionalValue (Functions.nonzeroN.apply (some k))
      (Value.mul (pred.bind f) (pred.bind g)) (some one))

private def sourceProduct (g : ℕ → Option ℝ) := productFrom g ((1 : ℤ) : ℝ)

private theorem sourceProduct_eq (g : ℕ → Option ℝ) :
    sourceProduct g = realProduct g :=
  (congrArg (productFrom g) Int.cast_one).trans (realProduct_fold g)

/-- Number of failures before r successes, extended to positive real r
    via the finite rising product for its generalized binomial coefficient. -/
private def withNegBinomial (shape probability : Option ℝ)
    (use : Program ℕ → Checked α) : Checked α :=
  assign (fields 2 [shape, probability] rfl) fun args =>
  let r := fieldAt (some args) 0 (of_decide_eq_true rfl)
  let p := fieldAt (some args) 1 (of_decide_eq_true rfl)
  let zero := realOfNat (bit (some false))
  let lower := assign (Value.lt zero r) fun positive =>
    assign (Value.le zero p) fun nonnegative =>
    ok (Value.and (some positive) (some nonnegative))
  let valid := sampleChecked lower fun bounds =>
    assign (Value.le p (realOfNat (bit (some true)))) fun upper =>
    ok (Value.and (some bounds) (some upper))
  sampleChecked valid fun accepted => check (some accepted) <|
    use ⟨sumNatValue (some fun i =>
      let shape := Functions.floorN.apply r
      let offset := Functions.subN.apply shape (some 1)
      let count := realOfNat (Binding.chooseValue (addN (some i) offset) offset)
      let rising := (sourceProduct fun j =>
        divR (addR r (realOfNat (some j))) (realOfNat (addN (some 1) (some j)))).bind fun f => f i
      let integral := eqR r (realOfNat shape)
      let ratio := addR (Value.mask integral count) (Value.mask (Value.not integral) rising)
      let failure := subR (some ((1 : ℤ) : ℝ)) p
      let weight := mulR (mulR ratio (Functions.powerR.apply p r))
        (Functions.powRN.apply failure (some i))
      scaleValue weight (diracValue (some i)))⟩

def negBinomial (shape probability : Option ℝ) : Checked ℕ :=
  withNegBinomial shape probability draw

def negBinomialLaw (shape probability : Option ℝ) : Checked (Law ℕ) :=
  withNegBinomial shape probability fun d => inferLaw fun _ => draw d

/-- The discrete uniform prelude evaluates the size of the interval, checks
    it is nonempty, then samples a counting measure restricted to that same
    interval. Index zero denotes the first integer at or above the lower endpoint. -/
def uniformInt (lo hi : Option ℝ) : Checked ℤ :=
  assign (fields 2 [lo,hi] rfl) fun endpoints =>
  let lo := fieldAt (some endpoints) 0 (of_decide_eq_true rfl)
  let hi := fieldAt (some endpoints) 1 (of_decide_eq_true rfl)
  let asReal (i : Option ℤ) := toReal (toRat i)
  let width := addZ (subZ (Functions.floorR.apply hi) (Functions.ceilR.apply lo)) (some 1)
  let size := Functions.maxR.apply (some ((0 : ℤ) : ℝ)) (asReal width)
  let nonempty := sampleChecked (draw (ret size)) fun n =>
    ok (nonzeroR (subR (some n) (realOfNat (bit (some false)))))
  sampleChecked nonempty fun valid => check (some valid) <|
    draw ⟨rangeValue (Functions.floorN.apply size) (some fun i =>
      let x := addZ (Functions.ceilR.apply lo) (toInt (some i))
      scaleValue (divR (some ((1 : ℤ) : ℝ)) size) (diracValue x))⟩

-- Keep arithmetic recognizable even when the carrier changes at a cast.
scoped infixl:65 " +ₙ " => addN
scoped infixl:65 " +ᵣ " => addR
scoped infixl:70 " *ₙ " => mulN
scoped infixl:70 " *ᵣ " => mulR

/-- Terminal PSI queries integrate over the joint distribution at the query
    point. The outer computation still accounts for the paths reaching it. -/
def normalizedLaw (d : Program α) : Option (D α) :=
  d.run.bind fun m => scaleValue (divR (some ((1 : ℤ) : ℝ)) (massValue (some m))) (some m)

def marginal (d : Program α) : Program (D α) :=
  sample d fun _ => ret (normalizedLaw d)

/-- A local query summarizes the joint distribution over every visit.
    Expectations average successful values, while marginals include
    failures when normalizing. The continuation evaluates the argument
    for its effects on the current path. The prefix is polymorphic in the
    result so earlier queries can feed each later joint and continuation. -/
def queryAtChecked {α β γ : Type} (summarize : Checked α → Option γ)
    (scope : ∀ σ : Type, (Checked α → (Option γ → Checked β) → Checked σ) → Checked σ) :
    Checked β :=
  let joint := scope α fun argument _ => argument
  scope β fun _ continueWith => continueWith (summarize joint)

/-- The sym moment is unnormalized. An error contributes zero, as in
    the two arms of its written outcome projection. -/
def momentDerivativeAt (f : Option (Closure ℝ ℝ)) (x : Option ℝ) : Option ℝ :=
  x.bind (Derivative.atPoint fun t =>
    massValue (weightValue (some some) (applyClosure f (some t)).run))

def checkedMomentDerivative (f : Option (CheckedClosure ℝ ℝ)) (x : Option ℝ) : Option ℝ :=
  x.bind (Derivative.atPoint fun t =>
    massValue (weightValue (some some) (successesReal (applyClosure f (some t))).run))

def mean (d : Program ℝ) : Option ℝ :=
  d.run.bind fun m =>
    Value.mul (massValue (weightValue (some some) (some m))) (Value.inv (massValue (some m)))

def expectation (d : Program α) (convert : Option α → Option ℝ) : Program ℝ :=
  sampleReal d fun _ => ret (mean (sampleReal d fun x => ret (convert (some x))))

def expectationReal (d : Program ℝ) : Program ℝ :=
  sampleReal d fun _ => ret (mean d)

/-- A checked expectation averages only successful outcomes of the joint
    distribution. Executing the argument in the caller still propagates
    its failures, rejections and nontermination. Checked division with denominator
    zero fails on visits that reach the query. In particular it cannot
    evaluate the continuation at a dummy value on a zero-weight row.
    An undefined joint or mass remains undefined. -/
def checkedMean (joint : Checked ℝ) : Checked ℝ :=
  assign joint.run fun markers =>
    let d := (successesReal ⟨some markers⟩).run
    let mass := massValue d
    branch (Value.not (nonzeroR mass)) fault
      (ok (divR (massValue (weightValue (some some) d)) mass))

/-- General checked expectations use a program as their summary, since
    the precondition on successful mass can fail. Evaluate this after
    evaluating the actual argument for its effects at the query site. -/
def meanAtChecked {β : Type}
    (scope : ∀ σ : Type, (Checked ℝ → (Checked ℝ → Checked β) → Checked σ) → Checked σ) :
    Checked β :=
  let joint := scope ℝ fun argument _ => argument
  scope β fun _ continueWith => continueWith (checkedMean joint)

def expectationChecked (d : Checked α) (convert : Option α → Option ℝ) : Checked ℝ :=
  sampleChecked d fun _ => checkedMean (sampleChecked d fun x => ok (convert (some x)))

def expectationCheckedReal (d : Checked ℝ) : Checked ℝ :=
  sampleChecked d fun _ => checkedMean d

/-- A scope reaching a terminal expectation has two interpretations.
First take the distribution of the argument over all visits. Then return
its mean on each actual visit, retaining the effects of evaluating the
argument. Both interpretations execute the same source prefix. -/
def expectationAt (scope : (Program ℝ → (Option ℝ → Program ℝ) → Program ℝ) → Program ℝ) : Program ℝ :=
  let joint := scope fun argument _ => argument
  scope fun _ evaluate => evaluate (mean joint)

def expectationAtChecked (scope : (Checked ℝ → (Checked ℝ → Checked ℝ) → Checked ℝ) → Checked ℝ) : Checked ℝ :=
  let joint := scope fun argument _ => argument
  scope fun _ evaluate => evaluate (checkedMean joint)

end
end QSym.PSI
