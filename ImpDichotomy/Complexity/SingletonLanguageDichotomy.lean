import ImpDichotomy.Complexity.TaylorCSPTractability

/-! # Theorem 2.3 for any language containing its singleton tables

The language need not be a particular numbered expansion. A unary singleton
may occur at any relation name, and other names or duplicate tables are
retained. The actual binary satisfiability language is unchanged.
-/

namespace ImpDichotomy.Complexity.SingletonLanguageDichotomy

variable {D : Type}

def ContainsAllSingletons (Γ : Language D) : Prop :=
  ∀ a : D,∃ r : Fin Γ.relationCount,Γ.arity r=1 ∧
    ∀ v : Fin (Γ.arity r) → D,v∈Γ.table r ↔ ∀ i,v i=a

theorem endomorphism_eq_identity {Γ : Language D} (hΓ : ContainsAllSingletons Γ)
    (e : endomorphisms Γ) : e.val=id := by
  funext a
  obtain ⟨r,hr,htable⟩ := hΓ a
  have ha : (fun _ : Fin (Γ.arity r) => a)∈Γ.table r :=
    (htable _).mpr (fun _ => rfl)
  have he := (htable _).mp (e.property r _ ha)
  exact he ⟨0,by omega⟩

theorem isCore {Γ : Language D} (hΓ : ContainsAllSingletons Γ) : Reduction.IsCore Γ := by
  intro e
  rw [endomorphism_eq_identity hΓ e]
  exact Function.injective_id

theorem dichotomy [Fintype D] [DecidableEq D] [Nonempty D] {k : ℕ}
    (Γ : Language D) (enumeration : D≃Fin k) (hΓ : ContainsAllSingletons Γ) :
    (HasTaylor Γ ∧ InP (CSPBinary.satisfiabilityLanguage Γ)) ∨
      (¬HasTaylor Γ ∧ NPComplete (CSPBinary.satisfiabilityLanguage Γ)) :=
  FiniteCSPDichotomy.core_dichotomy Γ enumeration (isCore hΓ)

end ImpDichotomy.Complexity.SingletonLanguageDichotomy
