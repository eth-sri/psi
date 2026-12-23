namespace QSym.PSI
open Distribution Distribution.Atomic
noncomputable section

/-- An inspection may distinguish approximants and need not be monotone.
For a pointwise recursive equation, require stability under *every*
interpretation of the other arguments. Compare unnormalized measures with
their visits, including the error marker. -/
def InspectionFixed (body : (σ → Program α) → σ → Program α) (x : σ)
    (r : TraceRow α) : Prop :=
  ∀ f, (f x).run = some r.law → (body f x).run = some r.law

def InspectionLeast (body : (σ → Program α) → σ → Program α) (x : σ)
    (r : TraceRow α) : Prop :=
  InspectionFixed body x r ∧ ∀ s, InspectionFixed body x s → r.model ≤ s.model

/-- Pointwise self-inspection of finite rows. In the absence of a
least solution retain the ordinary partial iteration semantics. Different presentations of a least
solution have identical partial probes, by Presents.eq_iff. -/
def inspectAt (body : (σ → Program α) → σ → Program α) (x : σ) : Program α := by
  classical
  exact ⟨if h : ∃ r, InspectionLeast body x r then some h.choose.law else (recursiveAt body x).run⟩

def inspectSelf (body : Program α → Program α) : Program α :=
  inspectAt (fun f _ => body (f ())) ()

theorem inspectAt_least (body : (σ → Program α) → σ → Program α) (x : σ)
    (r : TraceRow α)
    (fixed : ∀ f, (f x).run = some r.law → (body f x).run = some r.law)
    (least : ∀ d, (body (fun _ => ⟨some d⟩) x).run = some d →
      ∃ s : TraceRow α, d = s.law ∧ r.model ≤ s.model) :
    ProbeEq (inspectAt body x).run (some r.law) := by
  have minimal : InspectionLeast body x r := by
    refine ⟨fixed, fun s hs => ?_⟩
    obtain ⟨t, eq, le⟩ := least s.law (hs (fun _ => ⟨some s.law⟩) rfl)
    rwa [(s.tracks.eq_iff t.tracks).mpr (by rw [eq]; exact fun _ => rfl)]
  have h : ∃ s, InspectionLeast body x s := ⟨_,minimal⟩
  simp only [inspectAt, dif_pos h]
  exact (h.choose.tracks.eq_iff r.tracks).mp
    (le_antisymm (h.choose_spec.2 r fixed) (minimal.2 _ h.choose_spec.1))

/-- If the increasing zero-seeded chain already yields a *minimal*
solution, any least solution must agree with it on every probe. -/
theorem inspectAt_minimal (body : (σ → Program α) → σ → Program α) (x : σ)
    (r : TraceRow α)
    (fixed : ∀ f, (f x).run = some r.law → (body f x).run = some r.law)
    (minimal : ∀ d, (body (fun _ => ⟨some d⟩) x).run = some d →
      ∃ s : TraceRow α, d = s.law ∧ (s.model ≤ r.model → r.model ≤ s.model))
    (chain : ProbeEq (recursiveAt body x).run (some r.law)) :
    ProbeEq (inspectAt body x).run (some r.law) := by
  classical
  by_cases h : ∃ s, InspectionLeast body x s
  · simp only [inspectAt, dif_pos h]
    obtain ⟨t,eq,le⟩ := minimal h.choose.law (h.choose_spec.1 (fun _ => ⟨some h.choose.law⟩) rfl)
    rw [eq]
    have upper := h.choose_spec.2 r fixed
    rw [(h.choose.tracks.eq_iff t.tracks).mpr (by rw [eq]; exact fun _ => rfl)] at upper
    exact (t.tracks.eq_iff r.tracks).mp (le_antisymm upper (le upper))
  · simpa only [inspectAt, dif_neg h] using chain

/-- Cover the *entire* image of an inspection. An undefined read has
no defined result. A failed read propagates a fault. Otherwise there is
a real reading, including possible boundary points. -/
theorem readingImage {cb : Unit → Checked β} {k : ℝ → Checked α} {d : D (D α)}
    (h : (sampleChecked (sampleChecked (inferLaw cb) (fun m =>
        ok (errorPr (some m)))) k).run = some d) :
    d = .dirac .zero ∨ ∃ p, (k p).run = some d := by
  unfold inferLaw at h
  cases ht : (cb ()).run with
  | none => simp [ht, sampleChecked, sample, assign, bindValue] at h
  | some a =>
    cases hz : massValue (some a) with
    | none => simp [ht, hz, sampleChecked, sample, assign, bindValue] at h
    | some z =>
      by_cases zero : z = 0
      · left
        simp only [sampleChecked, sample, assign, ht, Option.some_bind, hz] at h
        simp [zero, sampleChecked, sample, assign, check, branch, fault, ret,
          Binding.conditionalValue, nonzeroR, Value.nonzero, bindValue, Distribution.bind,
          Value.not, massValue, integrate, diracValue, zeroValue] at h
        exact h.symm
      · right
        have test : nonzeroR (some z) = some true := by simp [nonzeroR,Value.nonzero,zero]
        simp only [sampleChecked, sample, assign, ht, Option.some_bind, hz, check, test,
          branch, Binding.conditionalValue, ↓reduceIte, ok, ret] at h
        cases sc : scaleValue (divR (some ((1 : ℤ) : ℝ)) (some z)) (some a) with
        | none => rw [sc] at h; simp [bindValue, diracValue] at h
        | some b =>
          rw [sc] at h
          cases val : errorPr (some b) with
          | none =>
            norm_num [sc, bindValue, diracValue, Distribution.bind, Value.not, Value.nonzero,
              massValue, integrate, val] at h
            contradiction
          | some p =>
            refine ⟨p, ?_⟩
            norm_num [sc, bindValue, diracValue, Distribution.bind, Value.not, Value.nonzero,
              massValue, integrate, val] at h
            exact h

-- For a mixed argument, reassembling all fields is the identity. Keep
-- this proof separate from any assumption on a closure in those fields.
macro "psi_pack_fields" : tactic => `(tactic|(
  simp only [fields, fieldValues, Option.some_bind, Option.map_some]
  apply congrArg some
  funext i
  fin_cases i <;> rfl))

macro "psi_open_fields" : tactic => `(tactic|(
  simp only [fields, fieldValues, consField, Option.some_bind, Option.map_some,
    realOfNat, toReal, toRat, toInt, Functions.castNZ, Functions.castZQ,
    Functions.castQR, Function1.apply]))

-- Unfold the local reified terms when a field projection sits under a
-- closure application. Unfolding does not use any equations from the trace.
open Lean Elab Tactic in
elab "psi_field_result" : tactic => do
  let mut names := #[]
  for (name, _) in (← getEnv).constants.map₂.toList do
    if let .str pre s := name then
      if pre == `QSym.BindingCertificate && (s.startsWith "t" || s.startsWith "n") &&
          (s.drop 1).toNat?.isSome then
        names := names.push (mkIdent name)
  evalTactic (← `(tactic| delta $names:ident*))
  evalTactic (← `(tactic|(
    simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Binding.Env.cons,
      Tensor.getValue, Tensor.pairValue, Tensor.consValue, Tensor.nilValue, Distribution.scaleValue,
      Distribution.diracValue, Distribution.addValue, Value.mul, Value.add, Functions.castNZ,
      Functions.castZQ, Functions.castQR, Function1.apply, Option.map, Option.bind]
    rfl)))

macro "psi_least_cases" : tactic => `(tactic|(
  intro d eq
  rcases readingImage eq with h | ⟨p,h⟩
  case' inl => subst d
  case' inr.intro =>
    psi_inspection_step at h
    try split_ifs at h
    all_goals simp at h
    all_goals subst d
  all_goals psi_inspection_step at eq
  all_goals try contradiction))

end
end QSym.PSI
