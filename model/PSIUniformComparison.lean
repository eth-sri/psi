namespace QSym.PSI
open Distribution
noncomputable section
namespace UniformComparison

inductive Op where
  | lt | le | eq | ne | ge | gt

def Op.test (op : Op) (c x : ℝ) : Bool :=
  match op with
  | .lt => decide (x < c)
  | .le => decide (x ≤ c)
  | .eq => decide (x = c)
  | .ne => decide (x ≠ c)
  | .ge => decide (c ≤ x)
  | .gt => decide (c < x)

def Op.swap : Op → Op
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | op => op

def Op.face (op : Op) (reversed : Bool) := if reversed then op.swap else op

-- The input may put the sample on the right. Keep that order in raw.
theorem face_test (op : Op) (reversed : Bool) (c x : ℝ) :
    (if reversed then op.test x c else op.test c x) = (op.face reversed).test c x := by
  cases reversed <;> cases op <;> simp [Op.face, Op.swap, Op.test, eq_comm]

def Op.below : Op → Bool
  | .lt | .le | .ne => true
  | _ => false

def Op.above : Op → Bool
  | .gt | .ge | .ne => true
  | _ => false

theorem left (op : Op) {c x : ℝ} (h : x < c) : op.test c x = op.below := by
  cases op <;> simp [Op.test, Op.below, h, h.le, h.ne, not_lt.mpr h.le, not_le.mpr h]

theorem right (op : Op) {c x : ℝ} (h : c < x) : op.test c x = op.above := by
  cases op <;> simp [Op.test, Op.above, h, h.le, h.ne', not_lt.mpr h.le, not_le.mpr h]

theorem visits (op : Op) (c : ℝ) (b : Bool) : ∃ x, op.test c x = b := by
  have hl := left op (show c - 1 < c by linarith)
  have hr := right op (show c < c + 1 by linarith)
  cases op <;> cases b <;> first
    | exact ⟨_, hl⟩
    | exact ⟨_, hr⟩
    | exact ⟨c, by simp [Op.test]⟩

private theorem uniform_law {a b : ℚ} (h : a < b) :
    (uniform a b h.le).run = Convolution.law (Uniform.pdf a b) := by
  have hr : (a : ℝ) < b := by exact_mod_cast h
  simp [uniform, uniformDraw, literalReal_eq, pointOrDensity, Binding.conditionalValue,
    Value.not, Value.nonzero, difference, ← sub_eq_add_neg, sub_ne_zero.mpr hr.ne,
    continuousDraw]
  apply Convolution.weight_law
  intro x
  by_cases hl : (a : ℝ) ≤ x <;> by_cases hu : x ≤ (b : ℝ) <;>
    simp [Uniform.pdf, Set.indicator, Value.le, Value.and, Value.mask, Value.mul,
      Value.inv, hl, hu, ← sub_eq_add_neg, sub_ne_zero.mpr hr.ne']

open MeasureTheory Uniform Uniform.Partition

private theorem two_pieces (op : Op) {a b : ℝ} (hab : a < b) (c : ℝ) (f : Bool → ℝ) :
    let q := (max a (min b c) - a) / (b - a)
    partialIntegral volume (fun x => some (pdf a b x * f (op.test c x))) =
      some (q * f op.below + (1 - q) * f op.above) := by
  let t := max a (min b c)
  let q := (t - a) / (b - a)
  let k := fun x => some (Presentation.dirac (op.test c x))
  have L : Piece k f (b-a)⁻¹ a t (atom q op.below) := by
    refine point (le_max_left _ _) (by simp [q, div_eq_mul_inv, mul_comm]) ?_
    intro x ha ht
    have hx : x < c := lt_of_lt_of_le ((lt_max_iff.mp ht).resolve_left (not_lt.mpr ha.le)) (min_le_right _ _)
    simp [k, left op hx]
  have R : Piece k f (b-a)⁻¹ t b (atom (1-q) op.above) := by
    refine point (max_le hab.le (min_le_left _ _)) ?_ ?_
    · unfold q
      field_simp [sub_ne_zero.mpr hab.ne']
    intro x ht hb
    have hx : c < x := (min_lt_iff.mp ((max_lt_iff.mp ht).2)).resolve_left (not_lt.mpr hb.le)
    simp [k, right op hx]
  have part := join _ L R
  change partialIntegral volume (fun x => some (pdf a b x * test k f x)) = _
  rw [Convolution.partial_of_integrable (pdf_int hab.le part.1), pairing hab.le, ← part.2]
  rfl

def probability (op : Op) (a b c : ℚ) : ℚ :=
  let q := (max a (min b c) - a) / (b - a)
  match op with
  | .lt | .le => q
  | .gt | .ge => 1 - q
  | .eq => 0
  | .ne => 1

theorem probability_valid (op : Op) (a b c : ℚ) (h : a < b) :
    0 ≤ probability op a b c ∧ probability op a b c ≤ 1 := by
  have ht := max_le h.le (min_le_left b c)
  have hn := div_nonneg (sub_nonneg.mpr (le_max_left a (min b c))) (sub_nonneg.mpr h.le)
  have hu := (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right ht a)
  cases op <;> simp [probability] <;> constructor <;> linarith

def raw (op : Op) (reversed : Bool) (a b c : ℚ) (h : a < b) : Program Bool :=
  sample (uniform a b h.le) fun x =>
    ret (some (if reversed then op.test x c else op.test c x))

def finite (op : Op) (a b c : ℚ) (h : a < b) : Program Bool :=
  flip (probability op a b c) (probability_valid op a b c h)

/-- A real comparison after a fresh sample has a finite presentation. The
proof tests undefined probes as well, even when the cut is a null event
or outside the sampling interval. -/
theorem pairing_eq (op : Op) (reversed : Bool) (a b c : ℚ) (h : a < b) (f : Bool → Option ℝ) :
    ((raw op reversed a b c h).run.bind fun d => integrate d f) =
      ((finite (op.face reversed) a b c h).run.bind fun d => integrate d f) := by
  simp only [raw, sample, uniform_law h, face_test, finite, flip, literalReal_eq]
  generalize op.face reversed = op
  change partialIntegral volume (fun x => Value.mul (some (pdf a b x)) (f (op.test c x))) =
    Value.add (Value.mul (some (((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * (probability op a b c : ℝ))) (f false))
      (Value.mul (some (probability op a b c : ℝ)) (f true))
  by_cases ht : ∀ b, f b ≠ none
  · let g := fun x => (f x).getD 0
    have hg (b : Bool) : f b = some (g b) := by
      cases hf : f b with
      | none => exact (ht b hf).elim
      | some x => simp [g, hf]
    simp only [hg, Value.mul, Value.add, two_pieces op (show (a : ℝ) < b by exact_mod_cast h)]
    cases op <;> simp [probability, Op.below, Op.above] <;> ring
  simp only [not_forall, ne_eq, not_not] at ht
  obtain ⟨y, hy⟩ := ht
  obtain ⟨x, hx⟩ := visits op c y
  rw [StepSource.partialIntegral_missing (x := x) (by simp [hx, hy, Value.mul])]
  cases y <;> simp [hy, Value.mul, Value.add]

#qsym_check_axioms pairing_eq

end UniformComparison

/- The finite presentation is chosen before forming a recursive kernel.
Neither a continuous integral node nor the atomic fixed point is unfolded
to guess a probability. -/
private def present {α : Type} (source law : Program α)
    (_h : ∀ f : α → Option ℝ, (source.run.bind fun d => integrate d f) =
      (law.run.bind fun d => integrate d f)) : Program α := law

open UniformComparison

def uniformGuard (op : UniformComparison.Op) (reversed : Bool)
    (a b c : ℚ) (h : a < b := by decide) : Program Bool :=
  present (raw op reversed a b c h) (finite (op.face reversed) a b c h)
    (pairing_eq op reversed a b c h)

private theorem sample_probe (d : Program α) (k : α → Program β) (f : β → Option ℝ) :
    ((sample d k).run.bind fun t => integrate t f) =
      (d.run.bind fun t => integrate t (fun x => (k x).run.bind fun y => integrate y f)) := by
  unfold sample
  cases d.run with
  | none => rfl
  | some t => exact Distribution.integrate_bind t _ f

/-- The continuation can fail, reject, or make further draws. -/
theorem uniformGuard_sample (op : UniformComparison.Op) (reversed : Bool) (a b c : ℚ)
    (h : a < b) (k : Bool → Program β) (f : β → Option ℝ) :
    ((sample (raw op reversed a b c h) k).run.bind fun d => integrate d f) =
      ((sample (uniformGuard op reversed a b c h) k).run.bind fun d => integrate d f) := by
  rw [sample_probe, sample_probe]
  exact pairing_eq op reversed a b c h _

theorem uniformGuard_checked (op : UniformComparison.Op) (reversed : Bool) (a b c : ℚ)
    (h : a < b) (k : Bool → Checked β) (f : D β → Option ℝ) :
    ((sampleChecked (draw (raw op reversed a b c h)) k).run.bind fun d => integrate d f) =
      ((sampleChecked (draw (uniformGuard op reversed a b c h)) k).run.bind fun d => integrate d f) := by
  unfold sampleChecked
  rw [sample_probe, sample_probe]
  exact uniformGuard_sample op reversed a b c h _ _

#qsym_check_axioms uniformGuard_sample
#qsym_check_axioms uniformGuard_checked

/-- Read an existing Boolean once. Its two values may select arbitrary
rational cut points. Widening a Boolean itself uses the cuts 1 and 0. -/
def uniformGuardChoice (op : UniformComparison.Op) (reversed : Bool)
    (a b yes no : ℚ) (test : Option Bool) (h : a < b := by decide) : Program Bool :=
  branch test (uniformGuard op reversed a b yes h) (uniformGuard op reversed a b no h)

theorem uniformGuardChoice_sample (op : UniformComparison.Op) (reversed : Bool)
    (a b yes no : ℚ) (test : Bool) (h : a < b) (k : Bool → Program β) (f : β → Option ℝ) :
    ((sample (raw op reversed a b (if test then yes else no) h) k).run.bind fun d => integrate d f) =
      ((sample (uniformGuardChoice op reversed a b yes no (some test) h) k).run.bind
        fun d => integrate d f) := by
  cases test
  · exact uniformGuard_sample op reversed a b no h k f
  · exact uniformGuard_sample op reversed a b yes h k f

#qsym_check_axioms uniformGuardChoice_sample

def uniformGuardChoiceChecked (op : UniformComparison.Op) (reversed : Bool)
    (a b yes no : ℚ) (test : Option Bool) (h : a < b := by decide) : Checked Bool :=
  branch test (draw (uniformGuard op reversed a b yes h)) (draw (uniformGuard op reversed a b no h))

theorem uniformGuardChoice_checked (op : UniformComparison.Op) (reversed : Bool)
    (a b yes no : ℚ) (test : Bool) (h : a < b) (k : Bool → Checked β) (f : D β → Option ℝ) :
    ((sampleChecked (draw (raw op reversed a b (if test then yes else no) h)) k).run.bind
        fun d => integrate d f) =
      ((sampleChecked (uniformGuardChoiceChecked op reversed a b yes no (some test) h) k).run.bind
        fun d => integrate d f) := by
  cases test
  · exact uniformGuard_checked op reversed a b no h k f
  · exact uniformGuard_checked op reversed a b yes h k f

#qsym_check_axioms uniformGuardChoice_checked

end
end QSym.PSI
