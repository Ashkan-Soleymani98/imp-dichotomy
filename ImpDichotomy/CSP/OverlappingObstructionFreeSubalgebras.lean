import ImpDichotomy.CSP.CenterBinaryInteraction
import ImpDichotomy.CSP.CenterFreeRelations

/-!
# Obstruction freedom from two overlapping covering subalgebras

A nonempty absorber or center meeting an obstruction-free subalgebra
contains that whole subalgebra. A common point then forces it to contain
the other subalgebra. Thus two covering, overlapping subalgebras certify
absence of proper nonempty binary absorbers and centers in the whole.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} {r : ℕ} {w : (Fin r → D) → D}

private theorem subset_of_restriction_eq_univ (A C : Set D)
    (h : ({a : A | a.val∈C} : Set A)=Set.univ) : A⊆C := by
  intro a ha
  have hx : (⟨a,ha⟩ : A)∈({a : A | a.val∈C} : Set A) := h.symm ▸ Set.mem_univ _
  exact hx

theorem noProperBinaryAbsorber_of_overlapping_cover
    (A B : Set D) (hA : IsSubuniverse w A) (hB : IsSubuniverse w B)
    (hcover : A∪B=Set.univ) (hmeet : (A∩B).Nonempty)
    (hnoA : NoProperBinaryAbsorber (restrictedOperation hA))
    (hnoB : NoProperBinaryAbsorber (restrictedOperation hB)) : NoProperBinaryAbsorber w := by
  intro C hCne hC
  have extend (S : Set D) (hS : IsSubuniverse w S)
      (hno : NoProperBinaryAbsorber (restrictedOperation hS)) (hne : (S∩C).Nonempty) : S⊆C := by
    have hne' : ({a : S | a.val∈C} : Set S).Nonempty := by
      obtain ⟨a,ha,hac⟩ := hne
      exact ⟨⟨a,ha⟩,hac⟩
    exact subset_of_restriction_eq_univ S C (hno _ hne' (hC.restrict_subalgebra hS))
  obtain ⟨c,hc⟩ := hCne
  have hcAB : c∈A∨c∈B := by change c∈A∪B;rw [hcover];trivial
  have both : A⊆C ∧ B⊆C := by
    rcases hcAB with hca | hcb
    · have hAC := extend A hA hnoA ⟨c,hca,hc⟩
      obtain ⟨a,ha,hb⟩ := hmeet
      exact ⟨hAC,extend B hB hnoB ⟨a,hb,hAC ha⟩⟩
    · have hBC := extend B hB hnoB ⟨c,hcb,hc⟩
      obtain ⟨a,ha,hb⟩ := hmeet
      exact ⟨extend A hA hnoA ⟨a,ha,hBC hb⟩,hBC⟩
  apply Set.eq_univ_of_forall
  intro a
  have ha : a∈A∨a∈B := by change a∈A∪B;rw [hcover];trivial
  exact ha.elim (fun hx => both.1 hx) (fun hx => both.2 hx)

theorem noProperCenter_of_overlapping_cover
    (A B : Set D) (hA : IsSubuniverse w A) (hB : IsSubuniverse w B)
    (hcover : A∪B=Set.univ) (hmeet : (A∩B).Nonempty)
    (hnoA : NoProperCenter (restrictedOperation hA))
    (hnoB : NoProperCenter (restrictedOperation hB)) : NoProperCenter w := by
  intro C hCne hC
  have extend (S : Set D) (hS : IsSubuniverse w S)
      (hno : NoProperCenter (restrictedOperation hS)) (hne : (S∩C).Nonempty) : S⊆C := by
    have hne' : ({a : S | a.val∈C} : Set S).Nonempty := by
      obtain ⟨a,ha,hac⟩ := hne
      exact ⟨⟨a,ha⟩,hac⟩
    exact subset_of_restriction_eq_univ S C (hno _ hne' (hC.restrict_of_nonempty hS hne))
  obtain ⟨c,hc⟩ := hCne
  have hcAB : c∈A∨c∈B := by change c∈A∪B;rw [hcover];trivial
  have both : A⊆C ∧ B⊆C := by
    rcases hcAB with hca | hcb
    · have hAC := extend A hA hnoA ⟨c,hca,hc⟩
      obtain ⟨a,ha,hb⟩ := hmeet
      exact ⟨hAC,extend B hB hnoB ⟨a,hb,hAC ha⟩⟩
    · have hBC := extend B hB hnoB ⟨c,hcb,hc⟩
      obtain ⟨a,ha,hb⟩ := hmeet
      exact ⟨extend A hA hnoA ⟨a,ha,hBC hb⟩,hBC⟩
  apply Set.eq_univ_of_forall
  intro a
  have ha : a∈A∨a∈B := by change a∈A∪B;rw [hcover];trivial
  exact ha.elim (fun hx => both.1 hx) (fun hx => both.2 hx)

end ImpDichotomy.CSP.AlgebraicReductions
