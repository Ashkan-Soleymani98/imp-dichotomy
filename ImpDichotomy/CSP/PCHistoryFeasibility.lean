import ImpDichotomy.CSP.StructuralChainIntersections
import ImpDichotomy.CSP.StructuralPartialSolutionChains

/-!
# PC restrictions survive feasible subdirect histories of other types

This applies in particular to actual propagation-tree solution algebras:
one-consistency supplies all stagewise subdirectness and feasibility.
A PC family which is initially feasible stays feasible through linear,
absorbing and central stages. No assertion that a linear class remains
center free is needed. These are relation-level statements; construction
of a final one-consistent PC refinement is a separate obligation.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} [Fintype I] {A : I → Type} [∀ i,Fintype (A i)] {r n : ℕ}

theorem mixed_linear_relation_feasible
    (v : ∀ i,(Fin r → A i) → A i) (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hr : 2≤r) {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation v) R)
    (hsub : IsSubdirectRelation R) {kind : ReductionKind} (hkind : kind≠.linear)
    (H L : ∀ i,Set (A i)) (hH : UniformStructuralFamily kind v H)
    (hL : UniformStructuralFamily .linear v L)
    (hneH : ∃ row∈R,∀ i,row i∈H i) (hneL : ∃ row∈R,∀ i,row i∈L i) :
    ∃ row∈R,(∀ i,row i∈H i) ∧ ∀ i,row i∈L i := by
  classical
  let wR := restrictedOperation hR
  have hwR : IsSpecialWeakNearUnanimity wR :=
    restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special v hv)
  let f := relationCoordinateHom v hR
  have hf : ∀ i,Function.Surjective (f i) := relationCoordinateHom_surjective v hR hsub
  have hHne : ({row : R | ∀ i,f i row∈H i} : Set R).Nonempty := by
    obtain ⟨row,hrow,hh⟩ := hneH
    exact ⟨⟨row,hrow⟩,hh⟩
  have hLne : ({row : R | ∀ i,f i row∈L i} : Set R).Nonempty := by
    obtain ⟨row,hrow,hl⟩ := hneL
    exact ⟨⟨row,hrow⟩,hl⟩
  have hHt := hH.preimage_of_nonempty hwR hr v f hf H hHne
  have hLt : HasStructuralType .linear wR {row : R | ∀ i,f i row∈L i} :=
    linear_hom_family_preimage hr v f L hL
  letI : Fintype R := Fintype.ofFinite _
  obtain ⟨row,hh,hl⟩ := structural_different_types_intersect hwR hr hHt hHne hLt hLne hkind
  exact ⟨row.val,row.property,hh,hl⟩

theorem pc_relation_feasible_through_nonPC_history
    (v : ∀ i,(Fin r → A i) → A i) (hv : ∀ i,IsSpecialWeakNearUnanimity (v i))
    (hr : 2≤r) (S : StructuralDomainChain v n)
    {R : Set (∀ i,A i)} (hR : IsSubuniverse (productOperation v) R)
    (hne : ∀ j,∃ row∈R,∀ i,row i∈S.domains j i)
    (hsub : ∀ j i,∀ a∈S.domains j i,
      ∃ row∈R,(∀ q,row q∈S.domains j q) ∧ row i=a)
    (H : ∀ i,Set (A i)) (hH : UniformStructuralFamily .pc v H)
    (hneH : ∃ row∈R,∀ i,row i∈H i) (hkinds : ∀ j,S.kinds j≠.pc)
    (j : Fin (n+1)) : ∃ row∈R,(∀ i,row i∈S.domains j i) ∧ ∀ i,row i∈H i := by
  classical
  let T := S.partialChain hv hr hR Finset.univ hne hsub
  let wR := restrictedOperation hR
  have hwR : IsSpecialWeakNearUnanimity wR :=
    restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special v hv)
  have hRsub : IsSubdirectRelation R := by
    intro i a
    obtain ⟨row,hrow,_,heq⟩ := hsub 0 i a (by rw [S.initial]; trivial)
    exact ⟨row,hrow,heq⟩
  let f := relationCoordinateHom v hR
  have hf : ∀ i,Function.Surjective (f i) := relationCoordinateHom_surjective v hR hRsub
  let C : Set R := {row | ∀ i,f i row∈H i}
  have hCne : C.Nonempty := by
    obtain ⟨row,hrow,hh⟩ := hneH
    exact ⟨⟨row,hrow⟩,hh⟩
  have hC : HasStructuralType .pc wR C := hH.preimage_of_nonempty hwR hr v f hf H hCne
  have hTne : ∀ j,(T.stages j).Nonempty := by
    intro j
    obtain ⟨row,hrow,hs⟩ := hne j
    exact ⟨⟨row,hrow⟩,fun i _ => hs i⟩
  letI : Fintype R := Fintype.ofFinite _
  obtain ⟨row,hh,hs⟩ := T.intersection_nonempty_of_different_kinds hwR hr hC hCne hTne hkinds j
  exact ⟨row.val,row.property,fun i => hs i (Finset.mem_univ _),hh⟩

end ImpDichotomy.CSP.AlgebraicReductions
