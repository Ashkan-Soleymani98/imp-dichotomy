import ImpDichotomy.CSP.ActiveLinkedDomains

/-!
# The actual smaller absorbing/central component in Zhuk 9.7

Nonlinkedness selects a proper actual linked component. Cruciality
constructs the paths needed for nonempty intersections at all occurring
variables, and unused variables keep their domains. The resulting
coordinate certificates retain the original common absorption term or
the actual guarded center restriction. Applying the smaller-instance
induction still requires the component's subdirectness/irreducibility.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X : Type} {A : X → Type} [∀ x, Finite (A x)] {m r : ℕ} {P : System X A m}
    [∀ j, DecidableEq (P.constraint j).Index] {w : ∀ x, (Fin r → A x) → A x}

theorem System.IsCrucial.exists_proper_absorbing_or_central_component
    {D : ∀ x, Set (A x)} (hcr : P.IsCrucial w D) (hD : ∀ x, (D x).Nonempty)
    (hone : P.IsOneConsistentOn D) (hnot : ¬P.IsLinked)
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    (hw : ∀ x, IsIdempotent (w x))
    {kind : ReductionKind} (hkind : kind = .absorbing ∨ kind = .central)
    (hfamily : UniformStructuralFamily kind w D) :
    ∃ C : ∀ x, Set (A x), ∃ hC : ∀ x, IsSubuniverse (w x) (C x),
      (∃ x, P.Occurs x ∧ C x ≠ Set.univ) ∧
      (∀ x, (C x ∩ D x).Nonempty) ∧
      P.IsOneConsistentOn (fun x => D x ∩ C x) ∧
      UniformStructuralFamily kind (fun x => restrictedOperation (hC x))
        (fun x => {c : C x | c.val ∈ D x}) := by
  classical
  unfold System.IsLinked at hnot
  push_neg at hnot
  obtain ⟨x, hx, a, b, hab⟩ := hnot
  obtain ⟨c, hc⟩ := hD x
  let C := P.activeLinkedDomain x c
  have hclosed : ∀ y, IsSubuniverse (w y) (C y) := P.activeLinkedDomain_closed hP hr hcycle hw x c
  have hne : ∀ y, (C y ∩ D y).Nonempty := by
    intro y
    obtain ⟨d, hdD, hdC⟩ := hcr.inter_activeLinkedDomain_nonempty hD hone x hx c hc y
    exact ⟨d, hdC, hdD⟩
  refine ⟨C, hclosed, ⟨x, hx, P.activeLinkedDomain_proper_of_unlinked_pair hx hab c⟩,
    hne, hone.inter_activeLinkedDomain x c, ?_⟩
  rcases hkind with rfl | rfl
  · exact hfamily.restrict_absorbing hclosed
  · exact hfamily.restrict_central hclosed hne

end ImpDichotomy.CSP.Heterogeneous
