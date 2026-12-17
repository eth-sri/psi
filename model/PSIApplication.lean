namespace QSym.PSI

/-- Expose the environment of a function body before comparing recursive
    programs. The argument is evaluated once, including when it is partial. -/
theorem openArgument {Γ : List Binding.Ty} {a b : Binding.Ty} (ξ : Env) (ρ : Binding.Env Γ)
    (body : Binding.Expr (a :: Γ) b) (arg : Binding.Expr Γ a) :
    (Binding.Expr.app (.lam body) arg).evalDirect ξ ρ =
      (arg.evalDirect ξ ρ).bind (fun v => body.evalDirect ξ (ρ.cons (some v))) := rfl

end QSym.PSI
