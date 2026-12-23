namespace QSym.PSI
open Distribution
noncomputable section

/- The checked prelude requires the side conditions below. We retain
   singular draws as point masses. The other cases use
   their densities against Lebesgue measure, with partial arithmetic. -/

private def continuousDraw (density : ℝ → Option ℝ) : Option (D ℝ) :=
  weightValue (some density) lebesgueValue

private def difference (x y : ℝ) : ℝ := x + ((-1 : ℤ) : ℝ) * y

private def pointOrDensity (center width : ℝ) (density : ℝ → Option ℝ) : Program ℝ :=
  ⟨Binding.conditionalValue (Value.not (Value.nonzero (some width)))
      (diracValue (some center)) (continuousDraw density)⟩

private def uniformDraw (lo hi : ℝ) : Program ℝ :=
  pointOrDensity lo (difference lo hi) fun x =>
    Value.mask (Value.and (Value.le (some lo) (some x)) (Value.le (some x) (some hi)))
      (Value.mul (some ((1 : ℤ) : ℝ)) (Value.inv (some (difference hi lo))))

def uniform (a b : ℚ) (_valid : a ≤ b) : Program ℝ :=
  uniformDraw (literalReal a) (literalReal b)

/-- The same Lebesgue density is used for sampling and for a fresh
continuous observation. A zero variance has a separate atomic law. -/
private def gaussDensity (m v x : ℝ) : Option ℝ :=
  let z := difference x m
  let exponent := Value.mul (some (((-1 : ℤ) : ℝ) * z^2))
    (Value.inv (some (((2 : ℤ) : ℝ) * v)))
  let normalizer := Functions.sqrtR.apply (some (((2 : ℤ) : ℝ) * Functions.pi * v))
  Value.mul (Functions.expR.apply exponent) (Value.inv normalizer)

/-- The center may depend on previous draws. The variance is a checked literal. -/
def gaussAt (m : ℝ) (variance : ℚ) (_valid : 0 ≤ variance) : Program ℝ :=
  let v := literalReal variance
  pointOrDensity m v (gaussDensity m v)

def gauss (μ variance : ℚ) (valid : 0 ≤ variance) : Program ℝ :=
  gaussAt (literalReal μ) variance valid

/-- Observing a fresh, nonsingular Gaussian coordinate at y weights the
continuation according to its likelihood there. Normalization occurs at the query. -/
def cobserveGauss (m : ℝ) (variance : ℚ) (y : ℝ) (rest : Program α)
    (_valid : 0 < variance) : Program α :=
  ⟨scaleValue (gaussDensity m (literalReal variance) y) rest.run⟩

private theorem literalReal_eq (q : ℚ) : literalReal q = (q : ℝ) :=
  if h : q.den = 1 then
    (if_pos h).trans ((Rat.cast_def q).trans
      ((congrArg (fun d : ℝ => (q.num : ℝ) / d)
        ((congrArg (fun n : ℕ => (n : ℝ)) h).trans Nat.cast_one)).trans (div_one _))).symm
  else if_neg h

private theorem gaussDensity_eq (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussDensity m v x = some (Gaussian.pdf m v x) :=
  let neg : ((-1 : ℤ) : ℝ) = -1 := (Int.cast_neg 1).trans (congrArg Neg.neg Int.cast_one)
  let diff : difference x m = x - m :=
    (congrArg (x + ·) ((congrArg (· * m) neg).trans (neg_one_mul m))).trans (sub_eq_add_neg x m).symm
  let square : ((-1 : ℤ) : ℝ) * difference x m ^ 2 = -((x - m)^2) :=
    (congrArg₂ (· * ·) neg (congrArg (· ^ 2) diff)).trans (neg_one_mul _)
  let denom : ((2 : ℤ) : ℝ) * v = 2 * v := congrArg (· * v) (Int.cast_ofNat 2)
  let density : ((2 : ℤ) : ℝ) * Functions.pi * v = 2 * Real.pi * v :=
    congrArg (fun t : ℝ => t * Real.pi * v) (Int.cast_ofNat 2)
  let hp := mul_pos (mul_pos zero_lt_two Real.pi_pos) hv
  let exponent := (Known.mul (congrArg some square)
    (Known.inv (congrArg some denom) (mul_pos zero_lt_two hv).ne')).trans
      (congrArg some ((neg_mul _ _).trans ((congrArg Neg.neg (mul_comm _ _)).trans (neg_mul _ _).symm)))
  let normalizer := Known.apply Functions.sqrtR (congrArg some density) hp.le
  (Known.mul (Known.apply Functions.expR exponent True.intro)
    (Known.inv normalizer (Real.sqrt_pos.mpr hp).ne')).trans (congrArg some (mul_comm _ _))

open scoped Classical in
private theorem nonzero_of_ne [Zero α] {x : α} (h : x ≠ 0) :
    Value.nonzero (some x) = some true :=
  congrArg some (decide_eq_true h)

/-- The sampler and observation use the same normalized density. -/
theorem gaussAt_law (m : ℝ) {v : ℚ} (hv : 0 < v) :
    (gaussAt m v hv.le).run = Convolution.law (Gaussian.pdf m (v : ℝ)) :=
  let hp : 0 < (v : ℝ) := Rat.cast_pos.mpr hv
  let nonzero := nonzero_of_ne hp.ne'
  (congrArg (fun t => (pointOrDensity m t (gaussDensity m t)).run) (literalReal_eq v)).trans
    (Binding.conditional_congr (congrArg Value.not nonzero) rfl (Convolution.weight_law (gaussDensity_eq m hp)))

theorem cobserveGauss_law (m : ℝ) {v : ℚ} (hv : 0 < v) (y : ℝ) (rest : Program α) :
    (cobserveGauss m v y rest hv).run =
      scaleValue (some (Gaussian.pdf m (v : ℝ) y)) rest.run :=
  congrArg (fun w => scaleValue w rest.run)
    ((congrArg (fun t => gaussDensity m t y) (literalReal_eq v)).trans
      (gaussDensity_eq m (Rat.cast_pos.mpr hv) y))

private def laplaceDensity (m b x : ℝ) : Option ℝ :=
  let exponent := Value.mul (some (((-1 : ℤ) : ℝ) * |difference x m|)) (Value.inv (some b))
  Value.mul (Functions.expR.apply exponent) (Value.inv (some (((2 : ℤ) : ℝ) * b)))

private def laplaceDraw (m b : ℝ) : Program ℝ :=
  pointOrDensity m b (laplaceDensity m b)

def laplaceAt (m : ℝ) (scale : ℚ) (_valid : 0 ≤ scale) : Program ℝ :=
  laplaceDraw m (literalReal scale)

def laplace (μ scale : ℚ) (valid : 0 ≤ scale) : Program ℝ :=
  laplaceAt (literalReal μ) scale valid

private def exponentialWeight (r x : ℝ) : Option ℝ :=
  let exponent := some (((-1 : ℤ) : ℝ) * x * r)
  Value.mul (some r) (Functions.expR.apply exponent)

private def exponentialDraw (r : ℝ) : Program ℝ :=
  ⟨continuousDraw fun x =>
    Value.mask (Value.le (some ((0 : ℤ) : ℝ)) (some x)) (exponentialWeight r x)⟩

def exponential (rate : ℚ) (_valid : 0 < rate) : Program ℝ :=
  exponentialDraw (literalReal rate)

/- For samplers in the checked prelude, retain the actual
   assertions, masked densities, and singular atoms. In particular the
   atom does not remove the Lebesgue part of a singular draw. -/

private def realInt (n : ℤ) : Option ℝ := some (n : ℝ)
private def half : Option ℝ := some ((1/2 : ℚ) : ℝ)
private def expPower (x : Option ℝ) := Functions.powerR.apply (some Functions.e) x
private def square (x : Option ℝ) := x.map (fun t => t ^ 2)
private def preludeZero := realOfNat (bit (some false))

/-- The caller checks parameter constraints. Inference then
    normalizes only the kernel of the particular distribution. -/
private def withExponential (rate : Option ℝ) (k : Program ℝ → Checked α) : Checked α :=
  assign rate fun r =>
  assign (Value.lt preludeZero (some r)) fun valid =>
  check (some valid) (k (exponentialDraw r))

def exponentialLaw (rate : Option ℝ) : Checked (Law ℝ) :=
  withExponential rate fun d => inferLaw fun _ => draw d

def checkedExponential (rate : Option ℝ) : Checked ℝ := withExponential rate draw

private def withScale (args : Option (Fields 2 ℝ)) (kernel : ℝ → ℝ → Program ℝ)
    (k : Program ℝ → Checked α) : Checked α :=
  assign args fun v =>
  let m := v ⟨0, of_decide_eq_true rfl⟩
  let scale := v ⟨1, of_decide_eq_true rfl⟩
  assign (Value.le preludeZero (some scale)) fun valid =>
  check (some valid) (k (kernel m scale))

private def gaussianDraw (m v : ℝ) : Program ℝ := pointOrDensity m v (gaussDensity m v)

def gaussLaw (args : Option (Fields 2 ℝ)) : Checked (Law ℝ) :=
  withScale args gaussianDraw fun d => inferLaw fun _ => draw d

def checkedGauss (args : Option (Fields 2 ℝ)) : Checked ℝ :=
  withScale args gaussianDraw draw

def checkedLaplace (args : Option (Fields 2 ℝ)) : Checked ℝ :=
  withScale args laplaceDraw draw

def laplaceLaw (args : Option (Fields 2 ℝ)) : Checked (Law ℝ) :=
  withScale args laplaceDraw fun d => inferLaw fun _ => draw d

private def withInterval (args : Option (Fields 2 ℝ)) (k : Program ℝ → Checked α) : Checked α :=
  assign args fun v =>
  let lo := v ⟨0, of_decide_eq_true rfl⟩
  let hi := v ⟨1, of_decide_eq_true rfl⟩
  assign (Value.le (some lo) (some hi)) fun valid =>
  check (some valid) <| k (uniformDraw lo hi)

def checkedUniform (args : Option (Fields 2 ℝ)) : Checked ℝ :=
  withInterval args draw

def uniformLaw (args : Option (Fields 2 ℝ)) : Checked (Law ℝ) :=
  withInterval args fun d => inferLaw fun _ => draw d

/-- A fresh continuous observation is a density likelihood. Only successful
    values contribute a density. An assertion in the observed expression
    retains its original probability and bypasses the continuation. -/
def cobserveDraw (d : Program ℝ) (target : Option ℝ) (rest : Program α) : Program α :=
  ⟨scaleValue (densityAtValue d.run target) rest.run⟩

def cobserveChecked (d : Checked ℝ) (target : Option ℝ) (rest : Checked α) : Checked α :=
  assign d.run fun markers =>
  let faults := scaleValue (errorPr (some markers)) (fault (α := α)).run
  let successes := cobserveDraw (successesReal ⟨some markers⟩) target rest
  ⟨addValue faults successes.run⟩

/-- A fault in an independent target follows the successful source
    executions, without conditioning on a value that was never produced. -/
def sampleTarget (incoming : Option ℝ) (target : Checked β)
    (k : β → Checked α) : Checked α :=
  sample target fun m =>
    branch (Value.not (nonzeroR (massValue (some m))))
      ⟨scaleValue incoming (fault (α := α)).run⟩
      (sample ⟨some m⟩ k)

/-- A fault in the source bypasses the target. -/
def cobservePair (d : Checked ℝ) (target : Checked β) (value : β → Option ℝ)
    (k : β → Checked α) : Checked α :=
  assign d.run fun markers =>
  let source := successesReal ⟨some markers⟩
  let early := scaleValue (errorPr (some markers)) (fault (α := α)).run
  let later := sampleTarget (massValue source.run) target fun y =>
    cobserveDraw source (value y) (k y)
  ⟨addValue early later.run⟩

/-- When the observed draw is named, its value in the continuation is
    the observed coordinate. Its own distribution closes over the preceding
    environment, before the new source name is bound. -/
def cobserveAt (score : Option ℝ → Program α → Program α) (target : Option ℝ)
    (k : ℝ → Program α) : Program α :=
  assign target fun x => score (some x) (k x)

/-- A continuous source keeps the support separate from its weight. The
    support also restricts the graph when observing a function of the draw. -/
structure ContinuousSource where
  support : ℝ → Option Bool
  weight : ℝ → Option ℝ

def uniformSource (a b : ℚ) (_valid : a < b) : ContinuousSource :=
  let lo := literalReal a
  let hi := literalReal b
  ⟨fun x => Value.and (Value.le (some lo) (some x)) (Value.le (some x) (some hi)),
   fun _ => divR (some ((1 : ℤ) : ℝ)) (some (difference hi lo))⟩

def gaussSource (m : ℝ) (v : ℚ) (_valid : 0 < v) : ContinuousSource :=
  ⟨fun _ => some true, gaussDensity m (literalReal v)⟩

def laplaceSource (m : ℝ) (b : ℚ) (_valid : 0 < b) : ContinuousSource :=
  ⟨fun _ => some true, laplaceDensity m (literalReal b)⟩

def exponentialSource (r : ℚ) (_valid : 0 < r) : ContinuousSource :=
  ⟨fun x => Value.le (some ((0 : ℤ) : ℝ)) (some x), exponentialWeight (literalReal r)⟩

/-- A preceding observation restricts the source at the original
    coordinate. Retain even exclusions of individual points, since a
    later continuous observation may select exactly one of them. -/
def observeSource (s : ContinuousSource) (test : ℝ → Option Bool) : ContinuousSource :=
  { s with support := fun t => Value.and (s.support t) (test t) }

def sourceMass (s : ContinuousSource) : Option ℝ :=
  massValue (continuousDraw fun t => Value.mask (s.support t) (s.weight t))

def cobserveSource (s : ContinuousSource) (x : Option ℝ) (rest : Program α) : Program α :=
  ⟨scaleValue (x.bind fun t => Value.mask (s.support t) (s.weight t)) rest.run⟩

/-- Conditioning on f(x) = y uses all the supported preimages of y.
    The graph kernel defines regularity and the Jacobian at each point.
    The source program supplies no inverse, root, or solution. -/
def cobserveMap (s : ContinuousSource) (f : ℝ → Option ℝ) (y : Option ℝ) : Program ℝ :=
  let kernel := GraphFibre.maskedKernel (some s.support) (some f)
  ⟨weightValue (some s.weight) (kernel.bind fun k => y.bind k)⟩

/-- A computed draw need not come with an explicit support predicate.
    At each preimage ask for its pointwise density. A zero density makes
    a critical point inactive. An atom there leaves the query undefined. -/
def densitySource (d : Program ℝ) : ContinuousSource :=
  let w := fun x => densityAtValue d.run (some x)
  ⟨fun x => nonzeroR (w x), w⟩

/-- The derivative of the observed map affects the successful fibre.
    Failures reached before the observation keep their own mass. -/
def cobserveCheckedMap (d : Checked ℝ) (f : ℝ → Option ℝ) (y : Option ℝ)
    (k : ℝ → Checked α) : Checked α :=
  assign d.run fun markers =>
    let prior := scaleValue (errorPr (some markers)) (fault (α := α)).run
    let s := densitySource (successesReal ⟨some markers⟩)
    let joint := sample (cobserveMap s f y) k
    ⟨addValue prior joint.run⟩

private def singularAtom (width center : Option ℝ) :=
  scaleValue (Value.mask (Value.not (nonzeroR width)) (realInt 1)) (diracValue center)

private def onHalfLine (x : Option ℝ) (body : Option ℝ) :=
  Value.mask (Value.le (negR x) (realInt 0)) body

private def positiveDraw (width : Option ℝ) (density : Option ℝ → Option ℝ) : Checked ℝ :=
  draw ⟨addValue (continuousDraw fun x => onHalfLine (some x)
    (Value.mask (nonzeroR width) (density (some x)))) (singularAtom width (realInt 0))⟩

def cauchy (center scale : Option ℝ) : Checked ℝ :=
  assign (fields 2 [center, scale] rfl) fun args =>
  let m := fieldAt (some args) 0 (of_decide_eq_true rfl)
  let s := fieldAt (some args) 1 (of_decide_eq_true rfl)
  let π := some Functions.pi
  let density := fun x =>
    let distance := realInt (-2) *ᵣ some x *ᵣ m *ᵣ π +ᵣ square m *ᵣ π +ᵣ square (some x) *ᵣ π
    Value.mask (nonzeroR s)
      (Value.inv (distance *ᵣ Value.inv (square s) +ᵣ π) *ᵣ Value.inv s)
  assign (Value.le preludeZero s) fun valid =>
    check (some valid) <| draw ⟨addValue (singularAtom s m) (continuousDraw density)⟩

def rayleigh (variance : Option ℝ) : Checked ℝ :=
  assign variance fun v =>
  assign (Value.le preludeZero (some v)) fun valid =>
  check (some valid) <| positiveDraw (some v) fun x =>
    x *ᵣ Value.inv (expPower (half *ᵣ square x *ᵣ Value.inv (some v))) *ᵣ Value.inv (some v)

def studentT (degrees : Option ℝ) : Checked ℝ :=
  assign degrees fun n =>
  let ν := some n
  let negHalf := some ((-1/2 : ℚ) : ℝ)
  let kernel := fun x => Functions.powerR.apply (realInt 1 +ᵣ square (some x) *ᵣ Value.inv ν)
    (negHalf +ᵣ negHalf *ᵣ ν)
  let density := fun x => Value.mask (nonzeroR ν)
    (kernel x *ᵣ Value.inv (massValue (continuousDraw kernel)))
  assign (Value.le preludeZero ν) fun valid =>
    check (some valid) <| draw ⟨addValue (continuousDraw density) (singularAtom ν (realInt 0))⟩

private def shapePower (shape x : Option ℝ) :=
  Functions.powerR.apply x (realInt (-1) +ᵣ shape)

/-- For a factor (-z)^(shape-1), include the endpoint z=0 only when the
power is defined there. Partial integration checks every point. -/
private def onShape (shape z : Option ℝ) (body : Option ℝ) :=
  Value.mask (Value.and (Value.le z (realInt 0))
    (Value.or (Value.le (realInt 1) shape) (Value.lt z (realInt 0)))) body

private def gammaNormalizer (shape : Option ℝ) (exponent : Option ℝ → Option ℝ) :=
  Value.inv (massValue (continuousDraw fun x => onShape shape (negR (some x))
    (shapePower shape (some x) *ᵣ Value.inv (expPower (exponent (some x))))))

private def checkedShapes (input : Option (Fields 2 ℝ))
    (lower : Option ℝ → Option ℝ → Option Bool)
    (k : Option ℝ → Option ℝ → Checked α) : Checked α :=
  assign input fun args =>
  let a := fieldAt (some args) 0 (of_decide_eq_true rfl)
  let b := fieldAt (some args) 1 (of_decide_eq_true rfl)
  let valid := assign (Value.le preludeZero a) fun ha =>
    assign (lower preludeZero b) fun hb => ok (Value.and (some ha) (some hb))
  sampleChecked valid fun h => check (some h) (k a b)

/-- The beta prelude uses both endpoint atoms when both shapes vanish,
    each with weight one half. The density and its normalizer share the
    support and powers. All powers stay inside their original masks. -/
private def withBeta (input : Option (Fields 2 ℝ)) (k : Program ℝ → Checked α) : Checked α :=
  checkedShapes input Value.le fun a b =>
  let support := fun x body =>
    onShape a (negR x) (onShape b (realInt (-1) +ᵣ x) body)
  let kernel := fun x => shapePower b (negR x +ᵣ realInt 1) *ᵣ shapePower a x
  let ha := nonzeroR a
  let hb := nonzeroR b
  let positive := fun (body : Option ℝ) => Value.mask ha (Value.mask hb body)
  let integral := massValue (continuousDraw fun x => support (some x) (kernel (some x)))
  let density := continuousDraw fun x => support (some x)
    (positive (kernel (some x) *ᵣ Value.inv integral))
  let atom := fun absent other center => scaleValue
    (Value.mask (Value.not absent)
      (Value.mask (Value.not other) (realInt 1 *ᵣ Value.inv (realInt 2)) +ᵣ Value.mask other (realInt 1)))
    (diracValue center)
  k ⟨addValue (addValue density (atom ha hb (realInt 0))) (atom hb ha (realInt 1))⟩

def beta (a b : Option ℝ) : Checked ℝ :=
  withBeta (fields 2 [a, b] rfl) draw

def betaLaw (args : Option (Fields 2 ℝ)) : Checked (Law ℝ) :=
  withBeta args fun d => inferLaw fun _ => draw d

private def withGamma (input : Option (Fields 2 ℝ)) (k : Program ℝ → Checked α) : Checked α :=
  checkedShapes input Value.lt fun a b =>
  let density := continuousDraw fun x => onShape a (negR (some x)) <|
    Value.mask (nonzeroR a) (shapePower a (some x) *ᵣ Value.inv (expPower (some x *ᵣ b)) *ᵣ
      gammaNormalizer a (mulR b))
  k ⟨addValue density (singularAtom a (realInt 0))⟩

def gamma (shape rate : Option ℝ) : Checked ℝ :=
  withGamma (fields 2 [shape, rate] rfl) draw

def gammaLaw (args : Option (Fields 2 ℝ)) : Checked (Law ℝ) :=
  withGamma args fun d => inferLaw fun _ => draw d

private def withWeibull (input : Option (Fields 2 ℝ)) (k : Program ℝ → Checked α) : Checked α :=
  checkedShapes input Value.le fun scale shape =>
  let hs := nonzeroR scale
  let hk := nonzeroR shape
  let zero := Value.mask (Value.not hk) (Value.mask hs (realInt 1)) +ᵣ
    Value.mask (Value.not hs) (realInt 1)
  let atom := scaleValue zero (diracValue (realInt 0))
  let c := Value.inv (Functions.powerR.apply scale shape)
  let density := continuousDraw fun x => onShape shape (negR (some x)) <|
    Value.mask hk <| Value.mask hs <|
      shape *ᵣ shapePower shape (some x) *ᵣ
        Value.inv (expPower (Functions.powerR.apply (some x) shape *ᵣ c)) *ᵣ c
  k ⟨addValue atom density⟩

def weibull (scale shape : Option ℝ) : Checked ℝ :=
  withWeibull (fields 2 [scale, shape] rfl) draw

def weibullLaw (args : Option (Fields 2 ℝ)) : Checked (Law ℝ) :=
  withWeibull args fun d => inferLaw fun _ => draw d

private def isIntegral (x : Option ℝ) : Checked Bool :=
  sampleChecked (draw (ret (Functions.floorR.apply x))) fun n =>
    ok (eqR x (toReal (toRat (some n))))

private def withChiSquared (degrees : Option ℝ) (f : Program ℝ → Checked α) : Checked α :=
  assign degrees fun n =>
  let k := some n
  let valid := assign (Value.le preludeZero k) fun nonnegative =>
    sampleChecked (isIntegral k) fun integral => ok (Value.and (some nonnegative) (some integral))
  let shape := half *ᵣ k
  sampleChecked valid fun h => check (some h) <|
  let density := continuousDraw fun x => onShape shape (negR (some x)) <|
    Value.mask (nonzeroR k) (shapePower shape (some x) *ᵣ gammaNormalizer shape id *ᵣ
      Value.inv (Functions.powerR.apply (realInt 2) shape) *ᵣ Value.inv (expPower (half *ᵣ some x)))
  f ⟨addValue density (singularAtom k (realInt 0))⟩

def chiSquared (degrees : Option ℝ) : Checked ℝ :=
  withChiSquared degrees draw

def chiSquaredLaw (degrees : Option ℝ) : Checked (Law ℝ) :=
  withChiSquared degrees fun d => inferLaw fun _ => draw d

end
end QSym.PSI
