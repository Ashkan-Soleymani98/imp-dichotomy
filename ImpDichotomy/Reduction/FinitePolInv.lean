import ImpDichotomy.Reduction.PolymorphismGadget
import ImpDichotomy.Algebra.LanguageClones

/-!
# Finite relation Pol--Inv via an actual primitive-positive gadget

Every relation on a finite domain that is preserved by all language
polymorphisms has an actual finite CSP presentation. The proof uses its
complete finite row enumeration as the height of the polymorphism gadget.
Zero height is essential: it handles the empty relation without silently
adding a false relation symbol or assuming the domain has two elements.
-/

namespace ImpDichotomy.Reduction

open Algebra

variable {D : Type} [Fintype D] {n : ℕ}

noncomputable def invariantPresentation (Γ : Language D) (R : Set (Fin n → D)) :
    PPPresentation Γ n := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  let m := Fintype.card R
  let code : R ≃ Fin m := Fintype.equivFin R
  let free : Fin n → (Fin m → D) := fun j i => (code.symm i).val j
  exact PPPresentation.ofFinite (polymorphismGadget Γ m) free

theorem invariantPresentation_relation (Γ : Language D) (R : Set (Fin n → D))
    (hR : (OperationClone.languagePolymorphisms Γ).Invariant R) :
    (invariantPresentation Γ R).relation = R := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  let m := Fintype.card R
  let code : R ≃ Fin m := Fintype.equivFin R
  let rows : Fin m → Fin n → D := fun i => (code.symm i).val
  let free : Fin n → (Fin m → D) := fun j i => rows i j
  change (PPPresentation.ofFinite (polymorphismGadget Γ m) free).relation = R
  rw [PPPresentation.ofFinite_relation]
  ext a
  constructor
  · rintro ⟨t, ht, hfree⟩
    have hpres := (mem_solutions_polymorphismGadget Γ m t).mp ht
    have hout := hR m t hpres rows (fun i => (code.symm i).property)
    exact hfree ▸ hout
  · intro ha
    let i : Fin m := code ⟨a, ha⟩
    refine ⟨projectionOperation i, (mem_solutions_polymorphismGadget Γ m _).mpr
      (preserves_projection i), ?_⟩
    funext j
    change (code.symm (code ⟨a, ha⟩)).val j = a j
    rw [code.symm_apply_apply]

theorem ppDefinable_iff_preserved (Γ : Language D) (R : Set (Fin n → D)) :
    PPDefinable Γ R ↔ (OperationClone.languagePolymorphisms Γ).Invariant R := by
  constructor
  · intro hR k t ht
    exact hR.preserved t ht
  · intro hR
    exact ⟨invariantPresentation Γ R, invariantPresentation_relation Γ R hR⟩

end ImpDichotomy.Reduction
