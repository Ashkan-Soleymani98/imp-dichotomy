import ImpDichotomy.CSP.OrbitCoverMaximality
import ImpDichotomy.CSP.CrucialRelationFamilies

/-!
# The exact inclusion-maximality hypothesis for copied-cover key tuples

The canonical orbit cover contains the original relation.  Consequently
one needs only inclusion-maximality among actual covers omitting the fixed
tuple, as in source 8.12.1/9.5.  No comparability with arbitrary unrelated
covers is assumed.
-/

namespace ImpDichotomy.CSP.OrbitCover

open Algebra Relations

variable {D X Y : Type} {Γ : Language D} [DecidableEq X]

theorem keyTuple_of_inclusion_maximal_cover [Finite X]
    (P : Instance Γ X) (P₀ : Instance Γ Y) (domains : Domains Y D)
    (p : X → Y) (hp : ∀ c ∈ P.constraints, c.renameVariables p ∈ P₀.constraints)
    (B : Finset X) (α : BoundaryValues (domains ∘ p) B)
    (hα : α ∉ boundaryRelation P (domains ∘ p) B)
    (hmax : ∀ C : Presentation P₀ (fun x : B => p x.val),
      boundaryRelation P (domains ∘ p) B ⊆ C.relation domains →
      α ∉ C.relation domains → C.relation domains = boundaryRelation P (domains ∘ p) B) :
    IsKeyTuple (boundaryRelation P (domains ∘ p) B) α := by
  classical
  refine ⟨hα, ?_⟩
  intro β hβ
  have hαorbit : α ∈ orbitRelation P (domains ∘ p) B β := by
    by_contra hnot
    let C := (canonicalPresentation P (domains ∘ p) B β).rebase p hp
    have heq : C.relation domains = orbitRelation P (domains ∘ p) B β :=
      canonicalPresentation_relation P (domains ∘ p) B β
    have hRsub : boundaryRelation P (domains ∘ p) B ⊆ C.relation domains := by
      rw [heq]
      exact boundaryRelation_subset_orbit P (domains ∘ p) B β
    have hsame := hmax C hRsub (by rw [heq]; exact hnot)
    have hmem : β ∈ C.relation domains := by
      rw [heq]
      exact mem_self_orbit P (domains ∘ p) B β
    exact hβ ((Eq.to_iff (congrArg (fun R => β ∈ R) hsame)).mp hmem)
  exact hαorbit

end ImpDichotomy.CSP.OrbitCover
