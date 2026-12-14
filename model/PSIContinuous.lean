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

/-- The center may depend on previous draws. The variance is a checked literal. -/
def gaussAt (m : ℝ) (variance : ℚ) (_valid : 0 ≤ variance := by decide) : Program ℝ :=
  let v := literalReal variance
  pointOrDensity m v fun x =>
    let z := difference x m
    let exponent := Value.mul (some (((-1 : ℤ) : ℝ) * z^2))
      (Value.inv (some (((2 : ℤ) : ℝ) * v)))
    let normalizer := Functions.sqrtR.apply (some (((2 : ℤ) : ℝ) * Functions.pi * v))
    Value.mul (Functions.expR.apply exponent) (Value.inv normalizer)

def gauss (μ variance : ℚ) (valid : 0 ≤ variance := by decide) : Program ℝ :=
  gaussAt (literalReal μ) variance valid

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
