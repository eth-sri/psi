namespace QSym.PSI
open Distribution Distribution.Atomic
noncomputable section

/-- Agreement on partial tests records visits even to zero-weight atoms.
Finite atomic reification need not preserve the syntax of a mixture. -/
def ProbeEq (d e : Option (D α)) : Prop :=
  ∀ t : α → Option ℝ, d.bind (fun a => integrate a t) = e.bind (fun b => integrate b t)

theorem ProbeEq.trans {d e f : Option (D α)} (a : ProbeEq d e) (b : ProbeEq e f) : ProbeEq d f :=
  fun t => (a t).trans (b t)

theorem ProbeEq.of_eq {d e : Option (D α)} (a : d = e) : ProbeEq d e := by
  cases a
  exact fun _ => rfl

theorem ProbeEq.total {d e f : Option (D α)} (a : ProbeEq d e) (b : TotalEq e f) :
    TotalEq d f := fun t => (a (some ∘ t)).trans (b t)

theorem ProbeEq.scale {d e : Option (D α)} (a : ProbeEq d e) (r : ℝ) :
    ProbeEq (scaleValue (some r) d) (scaleValue (some r) e) := by
  intro t
  simpa only [integrate_scaleValue] using congrArg (Value.mul (some r)) (a t)

theorem ProbeEq.normalized {d e f : Option (D α)} (a : ProbeEq d e) (b : Normalized e f) :
    Normalized d f := by
  obtain ⟨z,hz,he,h⟩ := b
  exact ⟨z,hz,(a (fun _ => some 1)).trans he,(a.scale _).total h⟩

theorem ProbeEq.sample {d e : Option (D α)} (a : ProbeEq d e) (k : α → Option (D β)) :
    ProbeEq (bindValue d (some k)) (bindValue e (some k)) := by
  intro t
  have step (v : Option (D α)) : (bindValue v (some k)).bind (fun b => integrate b t) =
      v.bind (fun b => integrate b fun x => (k x).bind fun y => integrate y t) := by
    cases v with
    | none => rfl
    | some x => exact integrate_bind x k t
  rw [step,step,a]

theorem ProbeEq.under {f g : α → Option (D β)} (h : ∀ x, ProbeEq (f x) (g x)) (v : Option (D α)) :
    ProbeEq (bindValue v (some f)) (bindValue v (some g)) := by
  intro t
  cases v with
  | none => rfl
  | some a =>
    change (Distribution.bind a f).bind (fun b => integrate b t) = (Distribution.bind a g).bind (fun b => integrate b t)
    rw [integrate_bind,integrate_bind]
    exact congrArg (integrate a) (funext fun x => h x t)

theorem ProbeEq.underChecked {f g : α → Option (D (D β))} (h : ∀ x, ProbeEq (f x) (g x))
    (d : Option (D (D α))) :
    ProbeEq (sampleChecked ⟨d⟩ (fun x => ⟨f x⟩)).run (sampleChecked ⟨d⟩ (fun x => ⟨g x⟩)).run := by
  refine ProbeEq.under (v := d) ?_
  intro marker
  dsimp only [branch]
  cases Value.not (Value.nonzero (massValue (some marker))) with
  | none => exact ProbeEq.of_eq rfl
  | some b =>
    cases b
    · exact ProbeEq.under h (some marker)
    · exact ProbeEq.of_eq rfl

theorem ProbeEq.expect {d e : Option (D α)} {t : α → ℝ} {u : ℝ} (a : ProbeEq d e)
    (h : ConditionalMean e t u) : ConditionalMean d t u := by
  obtain ⟨z,hz,hm,hi⟩ := h
  exact ⟨z,hz,(a (fun _ => some 1)).trans hm,(a (some ∘ t)).trans hi⟩

theorem ProbeEq.raw {d e : Option (D α)} {t : α → ℝ} {u : ℝ} (a : ProbeEq d e)
    (h : RawIntegral e t u) : RawIntegral d t u := (a (some ∘ t)).trans h

structure TraceRow (α : Type) where
  law : D α
  model : Model α
  tracks : Presents law model

def traceEmpty : TraceRow α := ⟨.zero, ⊥, .zero, visited_zero⟩
def tracePoint (x : α) : TraceRow α := ⟨.dirac x, (atom x,{x}), .dirac x,visited_dirac _⟩

def traceToss (p : ℝ) (yes no : TraceRow α) (a : 0 ≤ p := by norm_num)
    (b : p ≤ 1 := by norm_num) : TraceRow α :=
  ⟨.add (.scale (1-p) no.law) (.scale p yes.law), _,
   presents_sum (presents_scale no.tracks (sub_nonneg.mpr b)) (presents_scale yes.tracks a)⟩

/-- A checked trace follows the actual (unnormalized) body, including
rejected branches and visits. Rational comparisons are evaluated separately
at each step. Only this argument is fixed, so callbacks may be higher order. -/
def TracePath (body : (σ → Program α) → σ → Program α) (x : σ)
    (a b : TraceRow α) : Prop :=
  ∃ s : ℕ → TraceRow α,
    s 0 = a ∧
    (∀ n f, (f x).run = some (s n).law → (body f x).run = some (s (n+1)).law) ∧
    Monotone (fun n => (s n).model) ∧
    (⨆ n, (s n).model) = b.model

theorem TracePath.done {body : (σ → Program α) → σ → Program α} {x : σ}
    {a : TraceRow α} (same : ∀ f, (f x).run = some a.law → (body f x).run = some a.law) :
    TracePath body x a a := by
  exact ⟨fun _ => a, rfl, fun _ => same, monotone_const, iSup_const⟩

theorem TracePath.next {body : (σ → Program α) → σ → Program α} {x : σ}
    (b : TraceRow α) {a c : TraceRow α}
    (move : ∀ f, (f x).run = some a.law → (body f x).run = some b.law)
    (inc : a.model ≤ b.model) (tail : TracePath body x b c) :
    TracePath body x a c := by
  obtain ⟨s, rfl, follow, mono, top⟩ := tail
  let u : ℕ → TraceRow α := fun n => Nat.casesOn n a s
  refine ⟨u, rfl, ?_, monotone_nat_of_le_succ ?_, ?_⟩
  · rintro (_|n)
    · exact move
    · exact follow n
  · rintro (_|n)
    · exact inc
    · exact mono (Nat.le_succ n)
  · rw [← top]
    apply le_antisymm
    · apply iSup_le
      rintro (_|n)
      · exact inc.trans (le_iSup (fun k => (s k).model) 0)
      · exact le_iSup (fun k => (s k).model) n
    · exact iSup_le fun n => le_iSup (fun k => (u k).model) (n+1)

theorem traceFinite (body : (σ → Program α) → σ → Program α) (x : σ)
    (b : TraceRow α)
    (missing : ∀ f, (f x).run = none → (body f x).run = none)
    (path : TracePath body x traceEmpty b) :
    ProbeEq (recursiveAt body x).run (some b.law) := by
  let step : (σ → Option (D α)) → σ → Option (D α) := fun f y => (body (fun z => ⟨f z⟩) y).run
  let F := fun f => some (step f)
  change ProbeEq ((Recursion.settle (fun n => Recursion.iterate F n x)).orElse
    (fun _ => kernelValueAt step x)) _
  have absent (n : ℕ) : Recursion.iterate F n x = none := by
    induction n with
    | zero => rfl
    | succ i ih => exact missing (fun z => ⟨Recursion.iterate F i z⟩) ih
  have never : Recursion.settle (fun n => Recursion.iterate F n x) = none := by
    apply Recursion.settle_eq_none
    rintro ⟨w, k, h⟩
    exact Option.noConfusion ((absent k).symm.trans (h k le_rfl))
  rw [never]
  change ProbeEq (limitValue (fun n => iterateKernel step n x)) _
  obtain ⟨s, start, follow, mono, top⟩ := path
  have tracks : Approximates (fun n => iterateKernel step n x) (fun n => (s n).model) := by
    refine ⟨mono,fun n => ⟨(s n).law, ?_, (s n).tracks⟩⟩
    induction n with
    | zero => rw [start]; rfl
    | succ i ih => exact follow i (fun z => ⟨iterateKernel step i z⟩) ih
  obtain ⟨v,hv,hp⟩ := realize_presents b.tracks
  rw [limitValue_eq tracks,top,realizeChain_of_some hv]
  exact (hp.eq_iff b.tracks).mp rfl

private theorem program_mk {a : Program α} {v : Option (D α)} (h : a.run = v) :
    a = ⟨v⟩ := congrArg Program.mk h

/-- A branch is represented by scaling with 1 - p. QSym writes this
    coefficient using addition, multiplication and cast integer literals. -/
theorem traceComplement (p : ℝ) : 1 - p = ((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * p := by
  simp [sub_eq_add_neg]

macro "psi_trace_step" : tactic => `(tactic|(
    intro f h
    try simp only [traceToss, tracePoint, traceEmpty, assign, Option.some_bind] at h ⊢
    rw [program_mk h]
    psi_inspection_step))

macro "psi_trace_increasing" : tactic => `(tactic|(
    first
    | exact bot_le
    | exact le_rfl
    | constructor
      · intro z
        simp [traceToss, tracePoint, traceEmpty, scaleModel, sumModel]
        all_goals gcongr <;> first | positivity | exact le_add_self | exact le_self_add
      · simp [traceToss, tracePoint, traceEmpty, scaleModel, sumModel]))

end
end QSym.PSI
