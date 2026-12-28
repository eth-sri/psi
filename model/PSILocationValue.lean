namespace QSym.PSI
open Distribution
noncomputable section

/-- A promoted scalar can be passed through a kernel only with evidence
that its original strict assignment cannot fail. This keeps numeric casts
in the term without reducing their domain decisions during elaboration. -/
abbrev LocationValue := { x : Option ℝ // Value.Defined x }

def LocationValue.rational (q : ℚ) : LocationValue :=
  ⟨toReal (some q), Functions.castQR.total (fun _ => trivial) _ ⟨q,rfl⟩⟩

def LocationValue.integer (i : ℤ) : LocationValue :=
  ⟨toReal (toRat (some i)), Functions.castQR.total (fun _ => trivial) _
    (Functions.castZQ.total (fun _ => trivial) _ ⟨i,rfl⟩)⟩

def LocationValue.ofNat (n : Option ℕ) (hn : Value.Defined n) : LocationValue :=
  ⟨realOfNat n, Functions.castQR.total (fun _ => trivial) _
    (Functions.castZQ.total (fun _ => trivial) _
      (Functions.castNZ.total (fun _ => trivial) _ hn))⟩

def LocationValue.natural (n : ℕ) : LocationValue := ofNat (some n) ⟨n,rfl⟩
def LocationValue.position (j : ℤ) : LocationValue :=
  ofNat (Functions.floorN.apply (integer j).val)
    (Functions.floorN.total (fun _ => trivial) _ (integer j).property)

private def located (center : Option ℝ) (width : ℝ) (density : ℝ → Option ℝ) : Program ℝ :=
  ⟨Binding.conditionalValue (Value.not (Value.nonzero (some width)))
    (diracValue center) (continuousDraw density)⟩

private theorem located_eq (m : LocationValue) (k : Option ℝ → Program ℝ)
    (f : Program ℝ → Program α) :
    f (k m.val) = assign m.val (fun x => f (k (some x))) :=
  Exists.elim m.property (fun x h =>
    Eq.mpr (congrArg (fun v => f (k v) = assign v (fun y => f (k (some y)))) h) rfl)

private def normalKernel (v : ℝ) (m : Option ℝ) : Program ℝ :=
  located m v fun x =>
    let z := subR (some x) m
    let exponent := divR (negR (z.map (fun t => t^2))) (some (((2 : ℤ) : ℝ) * v))
    divR (Functions.expR.apply exponent)
      (Functions.sqrtR.apply (some (((2 : ℤ) : ℝ) * Functions.pi * v)))

private def laplaceKernel (b : ℝ) (m : Option ℝ) : Program ℝ :=
  located m b fun x =>
    let exponent := divR (negR (Value.abs (subR (some x) m))) (some b)
    divR (Functions.expR.apply exponent) (some (((2 : ℤ) : ℝ) * b))

def gaussLocated (m : LocationValue) (v : ℚ) (_valid : 0 ≤ v) : Program ℝ :=
  normalKernel (literalReal v) m.val
def laplaceLocated (m : LocationValue) (b : ℚ) (_valid : 0 ≤ b) : Program ℝ :=
  laplaceKernel (literalReal b) m.val

theorem gaussLocated_eq (m : LocationValue) (v : ℚ) (hv : 0 ≤ v) (f : Program ℝ → Program α) :
    f (gaussLocated m v hv) = assign m.val (fun x => f (gaussAt x v hv)) :=
  located_eq m (normalKernel (literalReal v)) f
#qsym_check_axioms gaussLocated_eq

theorem laplaceLocated_eq (m : LocationValue) (b : ℚ) (hb : 0 ≤ b) (f : Program ℝ → Program α) :
    f (laplaceLocated m b hb) = assign m.val (fun x => f (laplaceAt x b hb)) :=
  located_eq m (laplaceKernel (literalReal b)) f
#qsym_check_axioms laplaceLocated_eq

end
end QSym.PSI
