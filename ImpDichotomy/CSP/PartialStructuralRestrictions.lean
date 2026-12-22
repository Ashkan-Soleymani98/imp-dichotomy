import ImpDichotomy.CSP.RelationStructuralRestrictions

/-!
# Relation restrictions need surjectivity only at constrained coordinates

In the partially restricted solution algebras in Zhuk Theorem 8.26, the
existential coordinates need not remain subdirect. They carry full-set
restrictions, so no surjectivity is needed at those coordinates. At each
genuinely constrained coordinate we retain the actual surjective map.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} [Fintype I] {A : I → Type} {r : ℕ}

theorem center_partial_relation_restriction_of_nonempty
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsCenter (w i) (C i))
    (hsurj : ∀ i, C i = Set.univ ∨ Function.Surjective (relationCoordinateHom w hR i))
    (hne : ∃ row ∈ R, ∀ i, row i ∈ C i) :
    IsCenter (restrictedOperation hR) {row : R | ∀ i, row.val i ∈ C i} := by
  classical
  obtain ⟨row, hrow, hrowC⟩ := hne
  letI : Nonempty R := ⟨⟨row, hrow⟩⟩
  have hwR := restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special w hw)
  have hpre (i : I) : IsCenter (restrictedOperation hR) {row : R | row.val i ∈ C i} := by
    rcases hsurj i with hfull | honto
    · simpa only [hfull, Set.mem_univ, Set.setOf_true] using univ_isCenter hwR
    · exact (hC i).preimage (relationCoordinateHom w hR i) honto hwR
  have hne' : (⋂ i, {row : R | row.val i ∈ C i}).Nonempty :=
    ⟨⟨row, hrow⟩, Set.mem_iInter.mpr hrowC⟩
  simpa only [Set.iInter_setOf] using
    IsCenter.finite_intersection hwR (fun i => {row : R | row.val i ∈ C i}) hpre hne'

theorem pc_partial_relation_restriction
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsPCSubuniverse (w i) (C i))
    (hsurj : ∀ i, C i = Set.univ ∨ Function.Surjective (relationCoordinateHom w hR i)) :
    IsPCSubuniverse (restrictedOperation hR) {row : R | ∀ i, row.val i ∈ C i} := by
  have hwR := restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special w hw)
  apply IsPCSubuniverse.finite_intersection
  intro i
  rcases hsurj i with hfull | honto
  · simpa only [hfull, Set.mem_univ, Set.setOf_true] using
      (IsPCSubuniverse.univ (w := restrictedOperation hR))
  · exact IsPCSubuniverse.preimage_of_surjective (relationCoordinateHom w hR i) honto hwR (hC i)

end ImpDichotomy.CSP.AlgebraicReductions
