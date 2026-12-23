namespace QSym.PSI
open Distribution Distribution.Atomic
noncomputable section

/-- The first zero-initialized step already gives a fixed presentation.
The ordinary partial chain stays undefined. Recover the finite atomic
model through the original zero-seeded semantics. -/
theorem atFirst {α : Type} (body : Program α → Program α) (d : D α) (m : Model α)
    (missing : (body ⟨none⟩).run = none)
    (first : (body reject).run = some d)
    (stable : (body ⟨some d⟩).run = some d)
    (hm : Presents d m)
    (v : Option (D α)) (realize : ∀ s, realizeChain m s = v) :
    (recursive body).run = v := by
  let step : (Unit → Option (D α)) → Unit → Option (D α) := fun f _ => (body ⟨f ()⟩).run
  let F := fun f => some (step f)
  change (Recursion.settle (fun n => Recursion.iterate F n ())).orElse
    (fun _ => kernelValueAt step ()) = v
  have absent (n : ℕ) : Recursion.iterate F n () = none := by
    induction n with
    | zero => rfl
    | succ i ih =>
      change (body ⟨Recursion.iterate F i ()⟩).run = none
      rw [ih, missing]
  have never : Recursion.settle (fun n => Recursion.iterate F n ()) = none := by
    apply Recursion.settle_eq_none
    rintro ⟨w, k, h⟩
    exact Option.noConfusion ((absent k).symm.trans (h k le_rfl))
  rw [never]
  change limitValue (fun n => iterateKernel step n ()) = v
  have tail (n : ℕ) : iterateKernel step (n+1) () = some d := by
    induction n with
    | zero => exact first
    | succ i ih =>
      change (body ⟨iterateKernel step (i+1) ()⟩).run = some d
      rw [ih,stable]
  let s : ℕ → Model α := fun n => if n = 0 then ⊥ else m
  have tracks : Approximates (fun n => iterateKernel step n ()) s := by
    constructor
    · intro i j ij
      by_cases h : i = 0
      · simp [s,h]
      · simp [s,h,show j ≠ 0 by omega]
    · intro n
      cases n with
      | zero => exact ⟨.zero, rfl, Represents.zero, visited_zero⟩
      | succ i => exact ⟨d,tail i,hm⟩
  have sup : (⨆ n, s n) = m := by
    refine le_antisymm (iSup_le fun n => ?_) (le_iSup s 1)
    by_cases h : n = 0 <;> simp [s,h]
  rw [limitValue_eq tracks,sup,realize]

/-- Summarize the complete tree, including zero below a scaled branch.
Record visits separately from mass so no atom can disappear silently. -/
private def inspectModel (x : α) (seen : Bool) (w : ℝ) : Model α :=
  (fun y => ENNReal.ofReal w * atom x y, if seen then {x} else ∅)

structure Inspection (x : α) (d : D α) (seen : Bool) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  empty : seen = false → w = 0
  model : Presents d (inspectModel x seen w)

theorem inspectEmpty {x : α} : Inspection x .zero false 0 := by
  refine ⟨le_rfl, fun _ => rfl, ?_⟩
  simpa [inspectModel] using
    (show Presents (.zero : D α) ((fun _ => 0), ∅) from ⟨.zero, visited_zero⟩)

theorem inspectPoint (x : α) : Inspection x (.dirac x) true 1 := by
  refine ⟨zero_le_one, by simp, ?_⟩
  simpa [inspectModel] using
    (show Presents (.dirac x) (atom x, {x}) from ⟨.dirac _,visited_dirac _⟩)

theorem inspectToss {x : α} (p : ℝ) {d e : D α} {i j : Bool} {u v : ℝ}
    (yes : Inspection x d i u) (no : Inspection x e j v)
    (a : 0 ≤ p := by norm_num) (b : p ≤ 1 := by norm_num) :
    Inspection x (.add (.scale (1 - p) e) (.scale p d)) (j || i) ((1-p)*v+p*u) := by
  have b' := sub_nonneg.mpr b
  have hv := mul_nonneg b' no.nonneg
  have hu := mul_nonneg a yes.nonneg
  refine ⟨add_nonneg hv hu, ?_, ?_⟩
  · intro h
    simp at h
    rw [yes.empty h.2,no.empty h.1,mul_zero,mul_zero,add_zero]
  · have h := presents_sum (presents_scale no.model b') (presents_scale yes.model a)
    cases i <;> cases j <;>
      simpa [inspectModel, sumModel, scaleModel, ENNReal.ofReal_add hv hu,
        ENNReal.ofReal_mul b', ENNReal.ofReal_mul a, add_mul, mul_assoc] using h

theorem firstInspection (body : Program α → Program α) (x : α) {d : D α} {seen : Bool} {w : ℝ}
    (trace : Inspection x d seen w)
    (missing : (body ⟨none⟩).run = none)
    (first : (body reject).run = some d)
    (stable : (body ⟨some d⟩).run = some d) :
    (recursive body).run = some (if seen then
        if w = 1 then .dirac x else .scale w (.dirac x)
      else .zero) := by
  apply atFirst body d _ missing first stable trace.model
  intro s
  cases seen with
  | true => exact realizeChain_singleton x trace.nonneg s
  | false =>
    have zero : inspectModel x false w = ⊥ := by
      rw [trace.empty rfl]
      simp [inspectModel]
      rfl
    rw [zero]
    exact realizeChain_zero s

open Lean.Parser.Tactic in
macro "psi_inspection_step" loc:(location)? : tactic => `(tactic|(
    norm_num [sampleChecked, sample, assign, draw, fault, check, branch, observe,
        Binding.conditionalValue, ok, ret, reject, PSI.flip, PSI.coin, PSI.literalReal,
        inferLaw, errorPr, bitReal, nonzeroR, eqR, subR, divR, addR, mulR, negR, realOfNat,
        negZ, negQ, mulZ, mulQ, divQ, Functions.mulZ, Functions.mulQ, Functions.invQ, Function2.apply,
        toInt, toRat, toReal, Functions.castNZ, Functions.castZQ, Functions.castQR, Function1.apply,
        bindValue, Distribution.bind, addValue, scaleValue, zeroValue, diracValue,
        massValue, weightValue, weight, integrate, Value.add, Value.mul, Value.inv, Value.nonzero,
        Value.not, Value.mask, Value.lt, Value.le, Option.map, Option.bind] $[$loc]?))

end
end QSym.PSI
