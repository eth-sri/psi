/- Keep the assigned values abstract when relating a checked PSI prefix to
   the input DAG. The continuation may contain further loops and branches. -/
namespace QSym.PSI
open Distribution
variable {Γ : List Binding.Ty} {a b : Binding.Ty} {ξ : QSym.Env} {ρ : Binding.Env Γ}

structure MatchesRun (ξ : QSym.Env) (ρ : Binding.Env Γ) (s : Checked b.denote)
    (e : Binding.Expr Γ (.distribution (.distribution b))) : Prop where
  result : s.run = e.evalDirect ξ ρ

namespace MatchesRun

theorem step {x : Option a.denote} {k : a.denote → Checked b.denote}
    {t : Binding.Expr Γ a} {d : Binding.Expr (a :: Γ) (.distribution (.distribution b))}
    (hx : x = t.evalDirect ξ ρ)
    (h : ∀ z, MatchesRun ξ (ρ.cons (a := a) (some z)) (k z) d) :
    MatchesRun ξ ρ (assign x k) (.app (.lam d) t) :=
  ⟨congrArg₂ Option.bind hx (funext fun z => (h z).result)⟩

theorem guard {p : Option Bool} {s : Checked b.denote} {test : Binding.Expr Γ (.scalar .bool)}
    {t f : Binding.Expr Γ (.distribution (.distribution b))}
    (hp : p = test.evalDirect ξ ρ) (hf : (fault (α := b.denote)).run = f.evalDirect ξ ρ)
    (h : MatchesRun ξ ρ s t) :
    MatchesRun ξ ρ (check p s) (.conditional test t f) :=
  ⟨Binding.conditional_congr hp h.result hf⟩

end MatchesRun
end QSym.PSI
