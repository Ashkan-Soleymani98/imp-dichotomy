import ImpDichotomy.Complexity.ScopedArcNormalizationAlgebra
import ImpDichotomy.Complexity.ScopedPaletteFeasibility

/-! # Complete source guard contract of actual scoped arc normalization -/

namespace ImpDichotomy.Complexity.ScopedArcNormalizationMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

theorem normalize_flag (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (normalize (R := R) raw).1=decide
      ((∃i,(CSP.stabilize (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)).domains i=∅) ∨
        CSP.constraintsFeasibleCheck (ScopedPaletteMachine.numberedInstance P hcard)
          (CSP.stabilize (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)).domains=false) := by
  have ha := ScopedPreprocessingMachine.arc_on_representation P hcard raw hraw
  rw [ArcConsistencyMachine.report_canonical] at ha
  exact congrArg Prod.fst ha

theorem normalize_rejection_sound (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (normalize (R := R) raw).1=true) : ¬P.Solutions.Nonempty := by
  rw [normalize_flag P hcard raw hraw,decide_eq_true_eq] at h
  have hnone : ¬∃φ,φ∈(ScopedPaletteMachine.numberedInstance P hcard).Solutions ∧
      CSP.Respects (ScopedPaletteMachine.numberedDomains P) φ := by
    rcases h with he|hf
    · exact CSP.stabilized_empty_domain_unsatisfiable _ _ he
    · exact CSP.stabilized_infeasible_unsatisfiable _ _ hf
  exact fun hP => hnone ((ScopedPaletteMachine.numberedInstance_satisfiable_iff P hcard).mpr hP)

theorem normalize_nonreject_nonempty (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (normalize (R := R) raw).1=false) :
    ∀x∈P.vars,(normalizedDomains P hcard x).Nonempty := by
  rw [normalize_flag P hcard raw hraw,decide_eq_false_iff_not] at h
  intro x hx
  simp only [normalizedDomains,ScopedDomainRestoreMachine.restoredDomains,dif_pos hx]
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  exact h (Or.inl ⟨finiteScopeIndex P.vars ⟨x,hx⟩,he⟩)

theorem normalize_nonreject_feasible (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (h : (normalize (R := R) raw).1=false) :
    (P.withDomains (normalizedDomains P hcard)).ConstraintsFeasible := by
  rw [normalize_flag P hcard raw hraw,decide_eq_false_iff_not] at h
  apply ScopedPaletteMachine.numbered_feasible_implies (P.withDomains (normalizedDomains P hcard))
    (hcard.withDomains _)
  rw [show normalizedDomains P hcard=ScopedDomainRestoreMachine.restoredDomains P
    (CSP.stabilize (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)).domains from rfl,
    ScopedPaletteMachine.numberedDomains_restored]
  exact Bool.eq_true_of_not_eq_false (fun hf => h (Or.inr hf))

end ImpDichotomy.Complexity.ScopedArcNormalizationMachine
