import QSym.Limit
import QSym.DistributionWeightObservation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Order.Field

/-! The two real limits used in the translation of a first-moment derivative. -/
namespace PSI.DerivativeLimits
open Filter Topology

private theorem splitPunctured (f : ℝ → Option ℝ) (m : ℝ) :
    (QSym.Limit.along atBot (fun t : ℝ => f t⁻¹) = some m ∧
     QSym.Limit.along atTop (fun t : ℝ => f t⁻¹) = some m) ↔
    (∀ᶠ h in 𝓝[≠] (0 : ℝ), (f h).isSome) ∧
      Tendsto (fun h => (f h).getD 0) (𝓝[≠] (0 : ℝ)) (𝓝 m) := by
  rw [QSym.Limit.along_eq_some_iff, QSym.Limit.along_eq_some_iff,
    ← nhdsLT_sup_nhdsGT, eventually_sup, tendsto_sup, ← inv_atBot₀, ← inv_atTop₀]
  change _ ↔ ((∀ᶠ t in map Inv.inv atBot, (f t).isSome) ∧
               (∀ᶠ t in map Inv.inv atTop, (f t).isSome)) ∧
    Tendsto _ (map Inv.inv atBot) _ ∧ Tendsto _ (map Inv.inv atTop) _
  simp only [eventually_map, tendsto_map'_iff, Function.comp_def]
  tauto

/-- A finite derivative requires a first moment at the base point and at all
sufficiently nearby points. Outside this neighbourhood its values are immaterial. -/
theorem criterion (f : ℝ → Option ℝ) (x y m : ℝ) (hx : f x = some y) :
    let slope := fun t : ℝ => (f (x + t⁻¹)).map fun v => t * (v - y)
    (QSym.Limit.along atBot slope = some m ∧ QSym.Limit.along atTop slope = some m) ↔
    (∀ᶠ h in 𝓝[≠] (0 : ℝ), (f (x + h)).isSome) ∧
      HasDerivAt (fun z => (f z).getD 0) m x := by
  let d := fun h : ℝ => (f (x+h)).map fun v => h⁻¹ * (v-y)
  have h := splitPunctured d m
  simp only [d, inv_inv, Option.isSome_map] at h
  rw [hasDerivAt_iff_tendsto_slope_zero, hx, Option.getD_some]
  dsimp only
  rw [h]
  have valid (v : ℝ) : ((f (x + v)).map fun z => v⁻¹ * (z - y)).isSome = (f (x + v)).isSome := by
    cases f (x+v) <;> rfl
  simp only [valid]
  apply and_congr_right
  intro near
  apply Filter.tendsto_congr'
  filter_upwards [near] with v hv
  cases he : f (x + v) <;> simp_all [smul_eq_mul]

end PSI.DerivativeLimits

namespace PSI.DerivativeLimits
open Filter

inductive Expr where
  | const (n : ℤ)
  | var
  | add (a b : Expr)
  | mul (a b : Expr)
  | pow (a : Expr) (n : ℕ)
  | scale (p : ℝ) (a : Expr)

def Expr.eval : Expr → ℝ → ℝ
  | .const n, _ => n
  | .var, x => x
  | .add a b, x => a.eval x + b.eval x
  | .mul a b, x => a.eval x * b.eval x
  | .pow a n, x => a.eval x ^ n
  | .scale p a, x => p * a.eval x

/-- These are the scalar clauses emitted for the statically total polynomial
fragment. Arithmetic in their right hand sides is reduced by qsym. -/
def Expr.d : Expr → Expr
  | .const _ => .const 0
  | .var => .const 1
  | .add a b => .add a.d b.d
  | .mul a b => .add (.mul a.d b) (.mul a b.d)
  | .scale p a => .scale p a.d
  | .pow _ 0 => .const 0
  | .pow a (n+1) => .mul (.mul (.const (n+1 : ℕ)) (.pow a n)) a.d

theorem Expr.correct (e : Expr) (x : ℝ) : HasDerivAt e.eval (e.d.eval x) x := by
  induction e with
  | const n => simpa [Expr.d, Expr.eval] using (hasDerivAt_const x (n : ℝ))
  | var => simpa [Expr.d, Expr.eval] using (hasDerivAt_id x)
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | scale p a ha => exact ha.const_mul p
  | pow a n ha =>
    cases n with
    | zero => simpa [Expr.d, Expr.eval] using (hasDerivAt_const x (1 : ℝ))
    | succ n => simpa [Expr.d, Expr.eval] using ha.pow (n+1)

theorem Expr.momentLimits (e : Expr) (x : ℝ) :
    let slope := fun t : ℝ => some (t * (e.eval (x+t⁻¹) - e.eval x))
    QSym.Limit.along atBot slope = some (e.d.eval x) ∧
      QSym.Limit.along atTop slope = some (e.d.eval x) := by
  apply (criterion (fun z => some (e.eval z)) x (e.eval x) (e.d.eval x) rfl).2
  exact ⟨Filter.Eventually.of_forall (fun _ => rfl), e.correct x⟩

/-- A choice tree whose leaves are deterministic polynomials. The parameter
of each Bernoulli draw is independent of the derivative coordinate. -/
inductive Law where
  | leaf (e : Expr)
  | coin (p : ℝ) (yes no : Law)

def Law.draw : Law → ℝ → QSym.Distribution.D ℝ
  | .leaf e, x => .dirac (e.eval x)
  | .coin p yes no, x => .add (.scale (1-p) (no.draw x)) (.scale p (yes.draw x))

def Law.mean : Law → Expr
  | .leaf e => e
  | .coin p yes no => .add (.scale (1-p) no.mean) (.scale p yes.mean)

theorem Law.firstMoment (c : Law) (x : ℝ) :
    QSym.Distribution.massValue (QSym.Distribution.weightValue (some some) (some (c.draw x))) =
      some (c.mean.eval x) := by
  rw [QSym.Distribution.mass_weight_test]
  change QSym.Distribution.integrate (c.draw x) some = some (c.mean.eval x)
  induction c with
  | leaf e => rfl
  | coin p yes no hy hn =>
    simp only [Law.draw, QSym.Distribution.integrate, hy, hn, QSym.Value.mul, QSym.Value.add]
    rfl

end PSI.DerivativeLimits
