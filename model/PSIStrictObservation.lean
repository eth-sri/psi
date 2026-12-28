namespace QSym.PSI
noncomputable section

/-- Compute a density on a partial observation without first evaluating
the domain decision of a numeric cast. Each implementation must agree
with the original support and weight on both present and missing inputs. -/
class StrictScore (s : ContinuousSource) where
  score : Option ℝ → Option ℝ
  agrees (x : Option ℝ) :
    score x = x.bind (fun t => Value.mask (s.support t) (s.weight t))

def cobserveStrict (s : ContinuousSource) [d : StrictScore s] (x : Option ℝ)
    (rest : Program α) : Program α :=
  ⟨Distribution.scaleValue (d.score x) rest.run⟩

theorem cobserveStrict_eq (s : ContinuousSource) [d : StrictScore s] (x : Option ℝ)
    (rest : Program α) : cobserveStrict s x rest = cobserveSource s x rest :=
  congrArg (fun w => (⟨Distribution.scaleValue w rest.run⟩ : Program α)) (d.agrees x)
#qsym_check_axioms cobserveStrict_eq

instance strictLaplace (m : ℝ) (b : ℚ) (hb : 0 < b) : StrictScore (laplaceSource m b hb) where
  score x :=
    let scale := literalReal b
    let exponent := divR (negR (Value.abs (subR x (some m)))) (some scale)
    divR (Functions.expR.apply exponent) (some (((2 : ℤ) : ℝ) * scale))
  agrees x := match x with
    | none => rfl
    | some _ => rfl
#qsym_check_axioms strictLaplace

instance strictUniform (a b : ℚ) (h : a < b) : StrictScore (uniformSource a b h) where
  score x :=
    let lo := literalReal a
    let hi := literalReal b
    Value.mask (Value.and (Value.le (some lo) x) (Value.le x (some hi)))
      (divR (some ((1 : ℤ) : ℝ)) (some (difference hi lo)))
  agrees x := match x with
    | none => rfl
    | some _ => rfl
#qsym_check_axioms strictUniform

instance strictExponential (r : ℚ) (h : 0 < r) : StrictScore (exponentialSource r h) where
  score x :=
    let rate := some (literalReal r)
    Value.mask (Value.le (some ((0 : ℤ) : ℝ)) x)
      (mulR rate (Functions.expR.apply (mulR (negR x) rate)))
  agrees x := match x with
    | none => rfl
    | some _ => rfl
#qsym_check_axioms strictExponential

instance strictGauss (m : ℝ) (v : ℚ) (h : 0 < v) : StrictScore (gaussSource m v h) where
  score x :=
    let var := literalReal v
    let z := (subR x (some m)).map (fun t => t^2)
    let exponent := divR (negR z) (some (((2 : ℤ) : ℝ) * var))
    divR (Functions.expR.apply exponent)
      (Functions.sqrtR.apply (some (((2 : ℤ) : ℝ) * Functions.pi * var)))
  agrees x := match x with
    | none => rfl
    | some _ => rfl
#qsym_check_axioms strictGauss

end
end QSym.PSI
