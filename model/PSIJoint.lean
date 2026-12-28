namespace QSym.PSI
open Distribution
noncomputable section

/-- A sampled inference on a known chart. The graph is restricted at the
    observed coordinate, with all the returned components still present.
    The prior's normalizing constant includes errors and excludes rejected
    paths. It is computed before conditioning, independently of the value
    observed. An empty inference fails before any observation. -/
def sampleOnChart {α : Type} (prior restricted : Checked α) : Checked α :=
  assign (massValue prior.run) fun z =>
  check (nonzeroR (some z)) <|
    ⟨scaleValue (divR (some ((1 : ℤ) : ℝ)) (some z)) restricted.run⟩

end
end QSym.PSI
