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

/-- Locality is checked at each stage at this specific argument. Other
arguments may be undefined and can contain higher-order data. -/
theorem traceTwo (body : (σ → Program α) → σ → Program α) (x : σ)
    (a b : TraceRow α)
    (missing : ∀ f, (f x).run = none → (body f x).run = none)
    (first : ∀ f, (f x).run = some .zero → (body f x).run = some a.law)
    (second : ∀ f, (f x).run = some a.law → (body f x).run = some b.law)
    (stable : ∀ f, (f x).run = some b.law → (body f x).run = some b.law)
    (inc : a.model ≤ b.model) :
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
  have start : iterateKernel step 1 x = some a.law := first (fun _ => reject) rfl
  have tail (n : ℕ) : iterateKernel step (n+2) x = some b.law := by
    induction n with
    | zero => exact second (fun z => ⟨iterateKernel step 1 z⟩) start
    | succ i ih => exact stable (fun z => ⟨iterateKernel step (i+2) z⟩) ih
  let s : ℕ → Model α := fun n => if n = 0 then ⊥ else if n = 1 then a.model else b.model
  have tracks : Approximates (fun n => iterateKernel step n x) s := by
    constructor
    · intro i j ij
      dsimp [s]
      split_ifs <;> first | omega | exact bot_le | exact le_rfl | exact inc
    · rintro (_|_|n)
      · exact ⟨.zero, rfl, Represents.zero, visited_zero⟩
      · exact ⟨_,start,a.tracks⟩
      · exact ⟨_,tail n,b.tracks⟩
  have sup : (⨆ n, s n) = b.model := by
    refine le_antisymm (iSup_le fun n => ?_) (le_iSup s 2)
    dsimp [s]
    split_ifs <;> first | exact bot_le | exact inc | exact le_rfl
  obtain ⟨v,hv,hp⟩ := realize_presents b.tracks
  rw [limitValue_eq tracks,sup,realizeChain_of_some hv]
  exact (hp.eq_iff b.tracks).mp rfl

private theorem program_mk {a : Program α} {v : Option (D α)} (h : a.run = v) :
    a = ⟨v⟩ := congrArg Program.mk h

macro "psi_trace_steps" : tactic => `(tactic|(
    all_goals try (
      intro f h
      try simp only [traceToss, tracePoint, traceEmpty, assign, Option.some_bind] at h ⊢
      rw [program_mk h]
      psi_inspection_step)
    constructor
    · intro z
      simp [traceToss, tracePoint, traceEmpty, scaleModel, sumModel]
    · simp [traceToss, tracePoint, traceEmpty, scaleModel, sumModel]))

end
end QSym.PSI
