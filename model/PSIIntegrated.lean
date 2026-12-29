namespace QSym.PSI
open Distribution
noncomputable section

/-- Both modes evaluate precisely the same body. The extended interpreter
can assign a limit only at an input left undefined by the original kernel. -/
def recursiveWith (complete : Bool) (body : (σ → Program α) → σ → Program α)
    (init : σ) : Program α :=
  ⟨UniformExit.evalAt complete (fun k s => (body (fun x => ⟨k x⟩) s).run) init⟩

theorem recursiveWith_preserves {body : (σ → Program α) → σ → Program α}
    {init : σ} {d : D α} (h : (recursiveAt body init).run = some d) :
    (recursiveWith true body init).run = some d :=
  Integrated.preserves (body := fun k s => (body (fun x => ⟨k x⟩) s).run) (s := init) h

def testWith (complete : Bool) (cond : σ → Option Bool)
    (step : σ → (σ → Program α) → Program α)
    (init : σ) (exit : σ → Program α) : Program α :=
  recursiveWith complete (fun next x =>
    ⟨Binding.conditionalValue (cond x) (step x next).run (exit x).run⟩) init

def loopWith (complete : Bool) (cond : σ → Program Bool)
    (step : σ → (σ → Program α) → Program α)
    (init : σ) (exit : σ → Program α) : Program α :=
  recursiveWith complete (fun next x =>
    ⟨bindValue (cond x).run (some fun b =>
      Binding.conditionalValue (some b) (step x next).run (exit x).run)⟩) init

#qsym_check_axioms recursiveWith_preserves
end
end QSym.PSI
