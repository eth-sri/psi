/- For a real answer, the final application of a staged continuation
   preserves continuous fibres. The stages themselves return functions,
   so they use ordinary sampling. -/
namespace QSym.PSI
open Distribution
noncomputable section

private def finiteStepsReal (count : Option ℕ) (initial : Option σ)
    (body : (σ → Program ℝ) → σ → Program ℝ) : Program ℝ :=
  let steps : Option (ℕ → Option (D (Closure σ ℝ))) :=
    Recursion.fixedValue (some fun recCall => some fun fuel =>
      let stop := Value.not (nonzeroZ (toInt (some fuel)))
      let base := ret (closure fun _ => (reject : Program ℝ))
      let prev := (Functions.subN.apply (some fuel) (some 1)).bind recCall
      let step := sample ⟨prev⟩ fun next =>
        ret (closure (body fun x => ⟨next x⟩))
      (branch stop base step).run)
  let first := steps.bind fun go => count.bind go
  sampleReal ⟨first⟩ fun next => applyClosure (some next) initial

def forRowsReal (lo hi : Option ℤ) (index : ℤ → ι)
    (body : ι → σ → (σ → Program ℝ) → Program ℝ)
    (initial : σ) (exit : σ → Program ℝ) : Program ℝ :=
  let ceil := fun x => mulZ (some (-1)) (Functions.floorR.apply (toReal (toRat (mulZ (some (-1)) x))))
  let first := ceil lo
  let size := rangeSize first (ceil hi)
  finiteStepsReal (addN size (some 1)) (consField first (some initial)) fun next state =>
    let i := some state.1
    branch (Functions.ltZ.apply i hi)
      (body (index state.1) state.2 fun after =>
        assign (consField (addZ i (some 1)) (some after)) next)
      (exit state.2)

def recordTraverseReal (height : σ → Option ℕ) (body : (σ → Program ℝ) → σ → Program ℝ)
    (x : σ) : Program ℝ :=
  finiteStepsReal (height x) (some x) body

end
end QSym.PSI
