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

end
end QSym.PSI
