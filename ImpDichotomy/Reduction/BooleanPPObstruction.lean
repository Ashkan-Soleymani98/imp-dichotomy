import ImpDichotomy.Reduction.FinitePolInv
import ImpDichotomy.Algebra.FiniteBooleanObstruction
import ImpDichotomy.Algebra.SingletonExpansion

/-!
# Actual finite pp gadgets for bounded Boolean languages from no Taylor

For an idempotent polymorphism clone with no Taylor operation, the finite
Boolean coding constructs invariant lifts of every Boolean relation with
boundedly many tuples. The finite Pol--Inv theorem turns each lift into
an actual numbered pp presentation. The full singleton language supplies
the idempotence premise internally. This is a structural hardness result;
encoded gadget substitution and the NP-complete Boolean source remain
separate computational obligations.
-/

namespace ImpDichotomy.Reduction

open Algebra

variable {D : Type} [Fintype D]

def numberedRelation {I : Type} [Fintype I] (R : Set (I → D)) :
    Set (Fin (Fintype.card I) → D) :=
  {a | a ∘ Fintype.equivFin I ∈ R}

theorem ppDefinable_numbered_of_invariant {I : Type} [Fintype I]
    (Γ : Language D) (R : Set (I → D))
    (hR : (OperationClone.languagePolymorphisms Γ).Invariant R) :
    PPDefinable Γ (numberedRelation R) := by
  apply (ppDefinable_iff_preserved Γ _).mpr
  intro r g hg rows hrows
  exact hR r g hg (fun i => rows i ∘ Fintype.equivFin I) hrows

theorem exists_boolean_pp_obstruction (Γ : Language D)
    (hid : ∀ r (g : (Fin r → D) → D), Preserves Γ g → IsIdempotent g)
    (hnot : ¬HasTaylor Γ) (bound : ℕ) :
    ∃ W : BoundedBooleanCoding (OperationClone.languagePolymorphisms Γ)
        (Fintype.card (OperationClone.languagePolymorphisms Γ).BinaryOperation + bound + 2),
      Function.Surjective W.color ∧ ∀ a (R : Finset (Fin a → Fin 2)), R.card ≤ bound →
        PPDefinable Γ (numberedRelation (W.liftedRelation R)) := by
  let C := OperationClone.languagePolymorphisms Γ
  have hnotC : ¬C.HasTaylorOperation := hnot
  obtain ⟨W⟩ := C.exists_bounded_boolean_coding hid hnotC bound
  refine ⟨W, W.color_surjective, ?_⟩
  intro a R hcard
  apply ppDefinable_numbered_of_invariant Γ _
  apply W.liftedRelation_invariant R
  omega

theorem exists_boolean_pp_obstruction_singletons (Γ : Language D)
    (hnot : ¬HasTaylor Γ) (bound : ℕ) :
    ∃ W : BoundedBooleanCoding (OperationClone.languagePolymorphisms
        (partialSingletonExpansion Γ Finset.univ))
        (Fintype.card (OperationClone.languagePolymorphisms
          (partialSingletonExpansion Γ Finset.univ)).BinaryOperation + bound + 2),
      Function.Surjective W.color ∧ ∀ a (R : Finset (Fin a → Fin 2)), R.card ≤ bound →
        PPDefinable (partialSingletonExpansion Γ Finset.univ) (numberedRelation (W.liftedRelation R)) := by
  apply exists_boolean_pp_obstruction
  · intro r g hg
    exact ((preserves_fullSingletonExpansion_iff Γ g).mp hg).2
  · exact fun h => hnot ((hasTaylor_fullSingletonExpansion_iff Γ).mp h)

end ImpDichotomy.Reduction
