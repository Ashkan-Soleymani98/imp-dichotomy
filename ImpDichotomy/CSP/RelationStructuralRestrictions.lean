import ImpDichotomy.CSP.NonlinearTransport
import ImpDichotomy.CSP.CenterProjection
import ImpDichotomy.CSP.RelationProjectionHoms

/-!
# Structural restrictions in actual relation algebras

These are the nonlinear cases of Zhuk Lemma 7.25. Absorption uses one
actual common binary syntactic term, exactly as in the source. Central
restrictions retain an explicit nonempty intersection guard; PC
restrictions are finite intersections of genuine pulled-back PC classes.
The operations on all coordinate carriers may differ.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {r : ℕ}

def productCoordinateHom (w : ∀ i, (Fin r → A i) → A i) (i : I) :
    OperationHom (productOperation w) (w i) := ⟨fun a => a i, fun _ => rfl⟩

theorem productOperation_special (w : ∀ i, (Fin r → A i) → A i)
    (hw : ∀ i, IsSpecialWeakNearUnanimity (w i)) :
    IsSpecialWeakNearUnanimity (productOperation w) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a
    funext i
    exact (hw i).1.1 (a i)
  · intro x y p q
    funext i
    change productCoordinateHom w i (pointed (productOperation w) p x y) =
      productCoordinateHom w i (pointed (productOperation w) q x y)
    rw [OperationHom.map_pointed, OperationHom.map_pointed]
    exact (hw i).1.2 _ _ _ _
  · intro p x y
    funext i
    change productCoordinateHom w i
        (pointed (productOperation w) p x (pointed (productOperation w) p x y)) =
      productCoordinateHom w i (pointed (productOperation w) p x y)
    simp only [OperationHom.map_pointed]
    exact (hw i).2 _ _ _

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations ScopedInstance

variable {I : Type} {A : I → Type} {r : ℕ}

theorem relation_restriction_closed
    (w : ∀ i, (Fin r → A i) → A i) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsSubuniverse (w i) (C i)) :
    IsSubuniverse (restrictedOperation hR) {row : R | ∀ i, row.val i ∈ C i} := by
  intro rows hrows i
  exact hC i (fun j => (rows j).val i) (fun j => hrows j i)

theorem binary_relation_restriction_with
    (w : ∀ i, (Fin r → A i) → A i) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i))
    (term : AlgebraTerm r (Fin 2))
    (hterm : ∀ i, AbsorbsWith (w i) Set.univ (C i) term) :
    AbsorbsWith (restrictedOperation hR) Set.univ {row : R | ∀ i, row.val i ∈ C i} term := by
  intro rows _ j hj i
  change relationCoordinateHom w hR i (term.eval (restrictedOperation hR) rows) ∈ C i
  rw [OperationHom.map_term]
  exact hterm i _ (fun _ => Set.mem_univ _) j (fun p hp => hj p hp i)

theorem binary_relation_restriction
    (w : ∀ i, (Fin r → A i) → A i) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsSubuniverse (w i) (C i))
    (term : AlgebraTerm r (Fin 2))
    (hterm : ∀ i, AbsorbsWith (w i) Set.univ (C i) term) :
    BinaryAbsorbs (restrictedOperation hR) Set.univ {row : R | ∀ i, row.val i ∈ C i} :=
  ⟨Set.subset_univ _, isSubuniverse_univ _, relation_restriction_closed w hR C hC,
    term, binary_relation_restriction_with w hR C term hterm⟩

theorem center_relation_restriction_of_nonempty [Fintype I]
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (C : ∀ i, Set (A i)) (hC : ∀ i, IsCenter (w i) (C i))
    (hne : ∃ row ∈ R, ∀ i, row i ∈ C i) :
    IsCenter (restrictedOperation hR) {row : R | ∀ i, row.val i ∈ C i} := by
  classical
  obtain ⟨row, hrow, hrowC⟩ := hne
  letI : Nonempty R := ⟨⟨row, hrow⟩⟩
  have hwR := restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special w hw)
  have hpre (i : I) : IsCenter (restrictedOperation hR) {row : R | row.val i ∈ C i} :=
    (hC i).preimage (relationCoordinateHom w hR i)
      (relationCoordinateHom_surjective w hR hsub i) hwR
  have hne' : (⋂ i, {row : R | row.val i ∈ C i}).Nonempty :=
    ⟨⟨row, hrow⟩, Set.mem_iInter.mpr hrowC⟩
  simpa only [Set.mem_iInter, Set.iInter_setOf] using
    IsCenter.finite_intersection hwR (fun i => {row : R | row.val i ∈ C i}) hpre hne'

theorem pc_relation_restriction [Fintype I]
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (C : ∀ i, Set (A i))
    (hC : ∀ i, IsPCSubuniverse (w i) (C i)) :
    IsPCSubuniverse (restrictedOperation hR) {row : R | ∀ i, row.val i ∈ C i} := by
  have hwR := restrictedOperation_isSpecialWeakNearUnanimity hR (productOperation_special w hw)
  apply IsPCSubuniverse.finite_intersection
  intro i
  exact IsPCSubuniverse.preimage_of_surjective (relationCoordinateHom w hR i)
    (relationCoordinateHom_surjective w hR hsub i) hwR (hC i)

end ImpDichotomy.CSP.AlgebraicReductions
