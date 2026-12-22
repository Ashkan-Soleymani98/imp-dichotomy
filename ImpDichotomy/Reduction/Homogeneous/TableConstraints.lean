import ImpDichotomy.Reduction.Homogeneous.MonomialTables

/-! # Literal finite-numbered constraints over the fixed Supplement E language -/

namespace ImpDichotomy.Reduction.Homogeneous

noncomputable section

def tableConstraint {D V : Type} [Fintype D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (symbol : TableSymbol Γ d) (scope : Fin symbol.arity → V) :
    RationalConstraint (fixedLanguage Γ d label) V where
  symbol := Fintype.equivFin (TableSymbol Γ d) symbol
  scope := cast (congrArg (fun t : TableSymbol Γ d => Fin t.arity → V)
    ((Fintype.equivFin (TableSymbol Γ d)).symm_apply_apply symbol).symm) scope

private theorem cast_scope_holds {D V : Type} [Fintype D] {Γ : Language D} {d : ℕ}
    (label : D → ℚ) (s t : TableSymbol Γ d) (h : t=s) (scope : Fin s.arity → V) (φ : V → ℚ) :
    (φ ∘ cast (congrArg (fun t : TableSymbol Γ d => Fin t.arity → V) h.symm) scope)∈t.table label ↔
      (φ ∘ scope)∈s.table label := by
  cases h
  rfl

theorem tableConstraint_holds {D V : Type} [Fintype D] (Γ : Language D) (d : ℕ) (label : D → ℚ)
    (symbol : TableSymbol Γ d) (scope : Fin symbol.arity → V) (φ : V → ℚ) :
    (φ ∘ (tableConstraint Γ d label symbol scope).scope)∈
      (fixedLanguage Γ d label).table (tableConstraint Γ d label symbol scope).symbol ↔
        (φ ∘ scope)∈symbol.table label := by
  exact cast_scope_holds label symbol _ ((Fintype.equivFin (TableSymbol Γ d)).symm_apply_apply symbol) scope φ

end
end ImpDichotomy.Reduction.Homogeneous
