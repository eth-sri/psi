namespace QSym.PSI
open Distribution
noncomputable section

/- The checked prelude requires the side conditions below. We retain
   singular draws as point masses. All other cases are specified by
   their densities against Lebesgue measure, with partial arithmetic. -/

private def continuousDraw (density : ℝ → Option ℝ) : Option (D ℝ) :=
  weightValue (some density) lebesgueValue

private def difference (x y : ℝ) : ℝ := x + ((-1 : ℤ) : ℝ) * y

private def pointOrDensity (center width : ℝ) (density : ℝ → Option ℝ) : Program ℝ :=
  ⟨Binding.conditionalValue (Value.not (Value.nonzero (some width)))
      (diracValue (some center)) (continuousDraw density)⟩

def uniform (a b : ℚ) (_valid : a ≤ b := by decide) : Program ℝ :=
  let lo := literalReal a
  let hi := literalReal b
  pointOrDensity lo (difference lo hi) fun x =>
    Value.mask (Value.and (Value.le (some lo) (some x)) (Value.le (some x) (some hi)))
      (Value.mul (some ((1 : ℤ) : ℝ)) (Value.inv (some (difference hi lo))))

/-- The same Lebesgue density is used for sampling and for a fresh
continuous observation. A zero variance has a separate atomic law. -/
private def gaussDensity (m v x : ℝ) : Option ℝ :=
  let z := difference x m
  let exponent := Value.mul (some (((-1 : ℤ) : ℝ) * z^2))
    (Value.inv (some (((2 : ℤ) : ℝ) * v)))
  let normalizer := Functions.sqrtR.apply (some (((2 : ℤ) : ℝ) * Functions.pi * v))
  Value.mul (Functions.expR.apply exponent) (Value.inv normalizer)

/-- The center may depend on previous draws. The variance is a checked literal. -/
def gaussAt (m : ℝ) (variance : ℚ) (_valid : 0 ≤ variance := by decide) : Program ℝ :=
  let v := literalReal variance
  pointOrDensity m v (gaussDensity m v)

def gauss (μ variance : ℚ) (valid : 0 ≤ variance := by decide) : Program ℝ :=
  gaussAt (literalReal μ) variance valid

/-- Observing a fresh, nonsingular Gaussian coordinate at y weights the
continuation by its likelihood there. Normalization occurs at the query. -/
def cobserveGauss (m : ℝ) (variance : ℚ) (y : ℝ) (rest : Program α)
    (_valid : 0 < variance := by decide) : Program α :=
  ⟨scaleValue (gaussDensity m (literalReal variance) y) rest.run⟩

private theorem literalReal_eq (q : ℚ) : literalReal q = (q : ℝ) := by
  unfold literalReal
  split
  · rename_i h
    rw [Rat.cast_def]
    simp [h]
  · rfl

private theorem gaussDensity_eq (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussDensity m v x = some (Gaussian.pdf m v x) := by
  have hp : 0 < 2 * Real.pi * v := by positivity
  have hs := Real.sqrt_pos.2 hp
  simp [gaussDensity, difference, Function1.apply, Functions.expR, Functions.sqrtR, Functions.pi,
    Value.inv, Value.mul, hp.le, hs.ne', hv.ne', Gaussian.pdf]
  ring

/-- The sampler and observation use the same normalized density. -/
theorem gaussAt_law (m : ℝ) {v : ℚ} (hv : 0 < v) :
    (gaussAt m v hv.le).run = Convolution.law (Gaussian.pdf m (v : ℝ)) := by
  have hp : 0 < (v : ℝ) := by exact_mod_cast hv
  simp [gaussAt, pointOrDensity, continuousDraw, Binding.conditionalValue,
    literalReal_eq, Value.not, Value.nonzero, hp.ne']
  exact Convolution.weight_law (gaussDensity_eq m hp)

theorem cobserveGauss_law (m : ℝ) {v : ℚ} (hv : 0 < v) (y : ℝ) (rest : Program α) :
    (cobserveGauss m v y rest hv).run =
      scaleValue (some (Gaussian.pdf m (v : ℝ) y)) rest.run := by
  simp only [cobserveGauss, literalReal_eq, gaussDensity_eq m (show 0 < (v : ℝ) by exact_mod_cast hv)]

def laplaceAt (m : ℝ) (scale : ℚ) (_valid : 0 ≤ scale := by decide) : Program ℝ :=
  let b := literalReal scale
  pointOrDensity m b fun x =>
    let exponent := Value.mul (some (((-1 : ℤ) : ℝ) * |difference x m|)) (Value.inv (some b))
    Value.mul (Functions.expR.apply exponent) (Value.inv (some (((2 : ℤ) : ℝ) * b)))

def laplace (μ scale : ℚ) (valid : 0 ≤ scale := by decide) : Program ℝ :=
  laplaceAt (literalReal μ) scale valid

def exponential (rate : ℚ) (_valid : 0 < rate := by decide) : Program ℝ :=
  let r := literalReal rate
  ⟨continuousDraw fun x =>
    let exponent := some (((-1 : ℤ) : ℝ) * x * r)
    Value.mask (Value.le (some ((0 : ℤ) : ℝ)) (some x))
      (Value.mul (some r) (Functions.expR.apply exponent))⟩

/- For samplers defined by a checked prelude function, retain the actual
   assertions, masked densities, and singular atoms. In particular the
   atom does not remove the Lebesgue part of a singular draw. -/

private def realInt (n : ℤ) : Option ℝ := some (n : ℝ)
private def half : Option ℝ := some ((1/2 : ℚ) : ℝ)
private def expPower (x : Option ℝ) := Functions.powerR.apply (some Functions.e) x
private def square (x : Option ℝ) := x.map (fun t => t ^ 2)
private def preludeZero := realOfNat (bit (some false))

private def singularAtom (width center : Option ℝ) :=
  scaleValue (Value.mask (Value.not (nonzeroR width)) (realInt 1)) (diracValue center)

private def onHalfLine (x : Option ℝ) (body : Option ℝ) :=
  Value.mask (Value.le (negR x) (realInt 0)) body

private def positiveDraw (width : Option ℝ) (density : Option ℝ → Option ℝ) : Checked ℝ :=
  draw ⟨addValue (continuousDraw fun x => onHalfLine (some x)
    (Value.mask (nonzeroR width) (density (some x)))) (singularAtom width (realInt 0))⟩

def cauchy (center scale : Option ℝ) : Checked ℝ :=
  assign (fields 2 [center, scale]) fun args =>
  let m := fieldAt (some args) 0
  let s := fieldAt (some args) 1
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

private def gammaPower (shape x : Option ℝ) :=
  Functions.powerR.apply x (realInt (-1) +ᵣ shape)

private def gammaNormalizer (shape : Option ℝ) (exponent : Option ℝ → Option ℝ) :=
  Value.inv (massValue (continuousDraw fun x => onHalfLine (some x)
    (gammaPower shape (some x) *ᵣ Value.inv (expPower (exponent (some x))))))

def gamma (shape rate : Option ℝ) : Checked ℝ :=
  assign (fields 2 [shape, rate]) fun args =>
  let a := fieldAt (some args) 0
  let b := fieldAt (some args) 1
  let valid := assign (Value.le preludeZero a) fun ha =>
    assign (Value.lt preludeZero b) fun hb => ok (Value.and (some ha) (some hb))
  let density := continuousDraw fun x => onHalfLine (some x) <|
    Value.mask (nonzeroR a) (gammaPower a (some x) *ᵣ Value.inv (expPower (some x *ᵣ b)))
  let normalizer := Value.mask (Value.not (nonzeroR a)) (realInt 1) +ᵣ
    Value.mask (nonzeroR a) (gammaNormalizer a (mulR b))
  sampleChecked valid fun h => check (some h) <|
    draw ⟨weightValue (some fun _ => normalizer) (addValue density (singularAtom a (realInt 0)))⟩

private def isIntegral (x : Option ℝ) : Checked Bool :=
  sampleChecked (draw (ret (Functions.floorR.apply x))) fun n =>
    ok (eqR x (toReal (toRat (some n))))

def chiSquared (degrees : Option ℝ) : Checked ℝ :=
  assign degrees fun n =>
  let k := some n
  let valid := assign (Value.le preludeZero k) fun nonnegative =>
    sampleChecked (isIntegral k) fun integral => ok (Value.and (some nonnegative) (some integral))
  let shape := half *ᵣ k
  sampleChecked valid fun h => check (some h) <| positiveDraw k fun x =>
    gammaPower shape x *ᵣ gammaNormalizer shape id *ᵣ
      Value.inv (Functions.powerR.apply (realInt 2) shape) *ᵣ Value.inv (expPower (half *ᵣ x))

end
end QSym.PSI
