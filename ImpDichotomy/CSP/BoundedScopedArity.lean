import ImpDichotomy.CSP.IrreducibilityRecursiveInputs

/-! # The fixed arity bound retained by all recursive scoped inputs -/

namespace ImpDichotomy.CSP

variable {D : Type} [DecidableEq D] {n R : ℕ}

def ScopedInstance.BoundedArity (P : ScopedInstance (Fin n) D) (R : ℕ) : Prop :=
  ∀c∈P.constraints,c.scope.card≤R

omit [DecidableEq D] in
theorem ScopedInstance.BoundedArity.withDomains {P : ScopedInstance (Fin n) D}
    (h : P.BoundedArity R) (domains : Domains (Fin n) D) : (P.withDomains domains).BoundedArity R := h

theorem ScopedInstance.BoundedArity.project {P : ScopedInstance (Fin n) D}
    (h : P.BoundedArity R) (A : Finset (Fin n)) : (P.project A).BoundedArity R := by
  intro c hc
  obtain ⟨source,hs,_,rfl⟩:=(P.mem_projectedConstraints A c).mp hc
  exact (Finset.card_le_card Finset.inter_subset_left).trans (h source hs)

theorem ScopedInstance.BoundedArity.projectedSubinstance {P Q : ScopedInstance (Fin n) D}
    (h : P.BoundedArity R) (hQ : Q.IsProjectedSubinstance P) : Q.BoundedArity R := by
  intro c hc
  obtain ⟨source,hs,A,rfl⟩:=hQ.2.2 c hc
  exact (Finset.card_le_card Finset.inter_subset_left).trans (h source hs)

def maxLanguageArity (Γ : Language D) : ℕ := Finset.univ.sup Γ.arity

theorem scopedInstanceOf_boundedArity [Fintype D] {Γ : Language D} (P : Instance Γ (Fin n))
    (domains : Domains (Fin n) D) : (scopedInstanceOf P domains).BoundedArity (maxLanguageArity Γ) := by
  intro c hc
  obtain ⟨source,_,rfl⟩:=List.mem_map.mp hc
  exact (Finset.card_image_le.trans (by simp)).trans (Finset.le_sup (Finset.mem_univ source.symbol))

theorem IrreducibilityQuery.fiber_boundedArity {k m : ℕ} {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (h : P.BoundedArity R) (a : D) (ha : a∈P.domains q.variable.val) : (q.fiberInstance a ha).BoundedArity R := by
  let Q := propagatedProjection P hP q.1.1 q.1.2.val.partition
  exact h.projectedSubinstance (Q := Q) (P.project_isProjectedSubinstance _)

end ImpDichotomy.CSP
