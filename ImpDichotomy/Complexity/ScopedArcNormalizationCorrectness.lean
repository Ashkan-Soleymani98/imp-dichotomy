import ImpDichotomy.Complexity.MachineScopedArcNormalization
import ImpDichotomy.Complexity.ScopedPaletteCycleTransport

/-! # Solution preservation and exact one-consistency of actual scoped arc normalization -/

namespace ImpDichotomy.Complexity.ScopedArcNormalizationMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

theorem normalizedDomains_subset (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R) :
    ∀x,normalizedDomains P hcard x⊆P.domains x := by
  intro x
  by_cases hx : x∈P.vars
  · intro a ha
    simp only [normalizedDomains,ScopedDomainRestoreMachine.restoredDomains,dif_pos hx] at ha
    have h := (CSP.stabilize (ScopedPaletteMachine.numberedInstance P hcard)
      (ScopedPaletteMachine.numberedDomains P)).subset (finiteScopeIndex P.vars ⟨x,hx⟩)
    have hh := h ha
    simpa only [ScopedPaletteMachine.numberedDomains,Equiv.symm_apply_apply] using hh
  · rw [normalizedDomains_inactive P hcard x hx]

theorem normalized_respects_solution (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (φ : P.vars → D) (hφ : φ∈P.Solutions) : ∀x : P.vars,φ x∈normalizedDomains P hcard x.val := by
  let ψ : Fin P.vars.card → D := fun i => φ ((finiteScopeIndex P.vars).symm i)
  have hψ : ψ∈(ScopedPaletteMachine.numberedInstance P hcard).Solutions ∧
      CSP.Respects (ScopedPaletteMachine.numberedDomains P) ψ := by
    apply (ScopedPaletteMachine.numberedInstance_solution_iff P hcard ψ).mpr
    simpa only [ψ,Equiv.symm_apply_apply] using hφ
  have hstable := (CSP.stabilize (ScopedPaletteMachine.numberedInstance P hcard)
    (ScopedPaletteMachine.numberedDomains P)).preserves ψ hψ.1 hψ.2
  intro x
  have hx := hstable (finiteScopeIndex P.vars x)
  simpa only [normalizedDomains,ScopedDomainRestoreMachine.restoredDomains,dif_pos x.property,ψ,
    Equiv.symm_apply_apply] using hx

theorem normalize_solutions_eq (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R) :
    (P.withDomains (normalizedDomains P hcard)).Solutions=P.Solutions := by
  apply Set.ext
  intro φ
  constructor
  · rintro ⟨hdom,hsol⟩
    exact ⟨fun x => normalizedDomains_subset P hcard x.val (hdom x),hsol⟩
  · intro hφ
    exact ⟨normalized_respects_solution P hcard φ hφ,hφ.2⟩

omit [Fintype D] in
theorem stabilized_oneConsistent {Γ : ImpDichotomy.Language D} {N : ℕ}
    (P : Instance Γ (Fin N)) (A : CSP.Domains (Fin N) D) : CSP.IsOneConsistent P (CSP.stabilize P A).domains := by
  intro c hc i a ha
  have hfixed := (CSP.stabilize P A).fixed
  have hmem : a∈CSP.arcFilter P (CSP.stabilize P A).domains (c.scope i) := hfixed.symm ▸ ha
  have hs := ((CSP.mem_arcFilter_iff P _ _ _).mp hmem).2 c hc
  obtain ⟨u,hu,hadm,hvalue⟩:=(CSP.supportCheck_eq_true_iff c _ _ a).mp hs ⟨i,rfl⟩
  exact ⟨u,hu,hadm,hvalue i rfl⟩

theorem normalize_oneConsistent (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R) :
    (P.withDomains (normalizedDomains P hcard)).IsOneConsistent := by
  apply ScopedPaletteMachine.numbered_oneConsistent_implies (P.withDomains (normalizedDomains P hcard))
    (hcard.withDomains _)
  have hdom : ScopedPaletteMachine.numberedDomains (P.withDomains (normalizedDomains P hcard))=
      (CSP.stabilize (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)).domains := by
    funext i
    change normalizedDomains P hcard ((finiteScopeIndex P.vars).symm i).val=_
    simp only [normalizedDomains,ScopedDomainRestoreMachine.restoredDomains,dif_pos ((finiteScopeIndex P.vars).symm i).property]
    change (CSP.stabilize (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)).domains
      (finiteScopeIndex P.vars ((finiteScopeIndex P.vars).symm i))=_
    rw [Equiv.apply_symm_apply]
  rw [hdom]
  exact stabilized_oneConsistent (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)

end ImpDichotomy.Complexity.ScopedArcNormalizationMachine
