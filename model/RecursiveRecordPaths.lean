/- Finite-path observations for the recursive record representation.
   A label contains the nominal kind, ordinary fields, and child-array lengths.
   The schema determines legal field/index steps from that label. -/
namespace PSI.RecursiveRecord

universe u v
variable {Label : Type u} {Step : Type v} {valid : Label → Step → Bool}

inductive Record (Label : Type u) (Step : Type v) (valid : Label → Step → Bool) where
  | node (label : Label) (children : (e : Step) → valid label e = true → Record Label Step valid)

abbrev Tree := Record Label Step valid

def observe (tree : Tree (valid := valid)) : List Step → Option Label
  | [] => match tree with | .node label _ => some label
  | e :: rest =>
    match tree with
    | .node label children =>
      if h : valid label e = true then observe (children e h) rest else none

theorem root (v : Label) (children) :
    observe (Record.node (valid := valid) v children) [] = some v := rfl

theorem missing (v : Label) (children) (e : Step) (h : valid v e = false) (tail) :
    observe (Record.node (valid := valid) v children) (e :: tail) = none := by
  simp [observe, h]

theorem child (v : Label) (children) (e : Step) (h : valid v e = true) (tail) :
    observe (Record.node (valid := valid) v children) (e :: tail) =
      observe (children e h) tail := by
  simp [observe, h]

theorem observations_injective (x y : Tree (valid := valid))
    (equal : ∀ p, observe x p = observe y p) : x = y := by
  induction x generalizing y with
  | node label children ih =>
    cases y with
    | node label' children' =>
      have labels : label = label' := Option.some.inj (equal [])
      subst label'
      congr 1
      funext e h
      apply ih e h
      intro tail
      simpa only [child label children e h, child label children' e h] using equal (e :: tail)

section Kinds

variable {Kind : Type u} {Fields : Kind → Type v} [DecidableEq Kind]

/-- The implementation stores one partial function for each nominal record kind. -/
def atKind (k : Kind) : Option (Sigma Fields) → Option (Fields k)
  | none => none
  | some ⟨j, v⟩ => if h : j = k then some (h ▸ v) else none

theorem atKind_injective (x y : Option (Sigma Fields))
    (h : ∀ k, atKind k x = atKind k y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => obtain ⟨j, v⟩ := b; simpa [atKind] using h j
  | some a =>
    obtain ⟨i, u⟩ := a
    cases y with
    | none => simpa [atKind] using h i
    | some b =>
      obtain ⟨j, v⟩ := b
      by_cases same : j = i
      · subst j
        have values : u = v := by simpa [atKind] using h i
        cases values
        rfl
      · simp [atKind, same] at h
        exact False.elim (by simpa [same] using h i)

theorem typed_observations_injective {Edge : Type}
    {legal : Sigma Fields → Edge → Bool} (x y : Record _ _ legal)
    (same : ∀ k path, atKind k (observe x path) = atKind k (observe y path)) :
    x = y :=
  observations_injective x y (fun path => atKind_injective _ _ (fun k => same k path))

end Kinds

section Height

variable (edges : (l : Label) → List {e : Step // valid l e = true})

/-- For PSI arrays the children enumerate the finite in-bounds field/index ranges. -/
noncomputable def height : Tree (valid := valid) → Nat :=
  Record.rec (fun label _ childHeights =>
    1 + ((edges label).map (fun p => childHeights p.val p.property)).foldr Nat.max 0)

private theorem mem_le_max (n : Nat) (ns : List Nat) (h : n ∈ ns) :
    n ≤ ns.foldr Nat.max 0 := by
  induction ns with
  | nil => contradiction
  | cons a t ih =>
    simp only [List.mem_cons] at h
    cases h with
    | inl h => subst a; exact Nat.le_max_left _ _
    | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem height_pos (x : Tree (valid := valid)) : 0 < height edges x := by
  cases x
  simp only [height]
  omega

theorem child_height_lt (label : Label) (children) (e : Step) (h : valid label e = true)
    (listed : ⟨e, h⟩ ∈ edges label) :
    height edges (children e h) < height edges (Record.node label children) := by
  let hs := (edges label).map (fun p => height edges (children p.val p.property))
  change height edges (children e h) < 1 + hs.foldr Nat.max 0
  have mem : height edges (children e h) ∈ hs := List.mem_map.mpr ⟨⟨e, h⟩, listed, rfl⟩
  have le := mem_le_max _ _ mem
  omega

end Height

section Stages

variable {A D : Type} (step : (A → D) → A → D) (seed : A → D)

def stage : Nat → A → D
  | 0 => seed
  | n+1 => step (stage n)

/-- Below-rank observations determine the step, so a finite number of
approximants computes any fixed point on a finite receiver. -/
theorem stages_agree (rank : A → Nat) (positive : ∀ x, 0 < rank x)
    (localStep : ∀ x f g, (∀ y, rank y < rank x → f y = g y) → step f x = step g x)
    (fixed : A → D) (unfolded : ∀ x, fixed x = step fixed x)
    (n : Nat) (x : A) (bound : rank x ≤ n) : stage step seed n x = fixed x := by
  induction n generalizing x with
  | zero => have hx := positive x; omega
  | succ n ih =>
    change step (stage step seed n) x = fixed x
    rw [unfolded x]
    apply localStep
    intro y hy
    apply ih
    omega

end Stages
end PSI.RecursiveRecord
