import ImpDichotomy.CSP.PCEqualizerRestriction

/-! # PC presentations survive an actual finite family of identifications

The displayed full-image witnesses lie in the final identified relation,
so they remain witnesses at every intermediate identification. Induction
on the finite set performs literal equality restrictions and explicit
onto flattening homomorphisms. No occurrence-merge principle is assumed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D I : Type} [Fintype D] [DecidableEq I] {E : I → Type}
    [∀ i, Fintype (E i)] {r : ℕ} {w : (Fin r → D) → D}
    {v : ∀ i, (Fin r → E i) → E i}

def finiteHomEqualizer (f g : ∀ i, OperationHom w (v i)) (S : Finset I) : Set D :=
  {a | ∀ i ∈ S, f i a = g i a}

theorem finiteHomEqualizer_closed (f g : ∀ i, OperationHom w (v i)) (S : Finset I) :
    IsSubuniverse w (finiteHomEqualizer f g S) := by
  intro a ha i hi
  rw [(f i).map_operation,(g i).map_operation]
  exact congrArg (v i) (funext (fun j => ha j i hi))

theorem IsPCSubuniverse.restrict_to_finite_identifications
    (hw : IsSpecialWeakNearUnanimity w) (hv : ∀ i, IsSpecialWeakNearUnanimity (v i))
    (f g : ∀ i, OperationHom w (v i))
    (hfull : ∀ i, ∀ b : E i, ∃ a : D, (∀ j, f j a = g j a) ∧ f i a = b)
    {C : Set D} (hC : IsPCSubuniverse w C) (S : Finset I) :
    IsPCSubuniverse (restrictedOperation (finiteHomEqualizer_closed f g S))
      {a : finiteHomEqualizer f g S | a.val ∈ C} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let hS := finiteHomEqualizer_closed f g ∅
    let p := restrictedInclusionHom hS
    have hp : Function.Surjective p := by
      intro a
      exact ⟨⟨a,fun _ hi => (Finset.notMem_empty _ hi).elim⟩,rfl⟩
    exact hC.preimage_of_surjective p hp (restrictedOperation_isSpecialWeakNearUnanimity hS hw)
  | @insert i S hi ih =>
    let hS := finiteHomEqualizer_closed f g S
    let hT := finiteHomEqualizer_closed f g (insert i S)
    let fs := (f i).comp (restrictedInclusionHom hS)
    let gs := (g i).comp (restrictedInclusionHom hS)
    have hdiag : ∀ b : E i, ∃ a : finiteHomEqualizer f g S, fs a = b ∧ gs a = b := by
      intro b
      obtain ⟨a,ha,hb⟩ := hfull i b
      exact ⟨⟨a,fun j _ => ha j⟩,hb,(ha i).symm.trans hb⟩
    have hmerge := ih.restrict_to_equalizer
      (restrictedOperation_isSpecialWeakNearUnanimity hS hw) (hv i) fs gs hdiag
    let p : OperationHom (restrictedOperation hT)
        (restrictedOperation (homEqualizer_closed fs gs)) := {
      toFun := fun a => ⟨⟨a.val,fun j hj => a.property j (Finset.mem_insert_of_mem hj)⟩,
        a.property i (Finset.mem_insert_self _ _)⟩
      map_operation := fun _ => Subtype.ext (Subtype.ext rfl)
    }
    have hp : Function.Surjective p := by
      intro a
      have ha : a.val.val ∈ finiteHomEqualizer f g (insert i S) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact a.property
        · exact a.val.property j hj
      exact ⟨⟨a.val.val,ha⟩,Subtype.ext (Subtype.ext rfl)⟩
    exact hmerge.preimage_of_surjective p hp
      (restrictedOperation_isSpecialWeakNearUnanimity hT hw)

end ImpDichotomy.CSP.AlgebraicReductions
