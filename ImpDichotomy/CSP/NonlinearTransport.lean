import ImpDichotomy.CSP.ReductionStrategy
import ImpDichotomy.CSP.CenterBinaryInteraction
import ImpDichotomy.CSP.PCRelativeIntersections

/-!
# Exact nonlinear intersection transport, including empty outcomes

These are the absorbing/central/PC parts of Zhuk Lemmas 7.28–7.30.
Structural certificates use the actual restricted algebra. Nonempty
intersections transport their type; the total theorem keeps an empty
intersection as an explicit alternative. This does not assert the false
unrestricted empty-center transport exhibited by EmptyCenterCounterexample.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E : Type} {r : ℕ}

def HasNonlinearType (kind : ReductionKind) (w : (Fin r → D) → D) (B : Set D) : Prop :=
  match kind with
  | .absorbing => BinaryAbsorbs w Set.univ B
  | .central => IsCenter w B
  | .pc => IsPCSubuniverse w B
  | .linear => False

theorem HasNonlinearType.closed {kind : ReductionKind} {w : (Fin r → D) → D} {B : Set D}
    (h : HasNonlinearType kind w B) (hw : IsSpecialWeakNearUnanimity w) : IsSubuniverse w B := by
  cases kind with
  | absorbing => exact BinaryAbsorbs.closed h
  | central => exact IsCenter.closed h
  | pc => exact IsPCSubuniverse.closed hw.1.1 h
  | linear => exact h.elim

theorem HasNonlinearType.preimage_of_surjective
    {kind : ReductionKind} {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f : OperationHom wD wE) (hsurj : Function.Surjective f) (hw : IsSpecialWeakNearUnanimity wD)
    {B : Set E} (hB : HasNonlinearType kind wE B) : HasNonlinearType kind wD (f ⁻¹' B) := by
  cases kind with
  | absorbing => exact hB.preimage f
  | central => exact hB.preimage f hsurj hw
  | pc => exact IsPCSubuniverse.preimage_of_surjective f hsurj hw hB
  | linear => exact hB.elim

theorem nonlinear_intersection_transport_of_nonempty [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    {kind kindA : ReductionKind} {A B : Set D}
    (hA : HasNonlinearType kindA w A) (hB : HasNonlinearType kind w B)
    (hne : (A ∩ B).Nonempty) :
    HasNonlinearType kind (restrictedOperation (hA.closed hw)) {a : A | a.val ∈ B} := by
  cases kind with
  | absorbing => exact hB.restrict_subalgebra (hA.closed hw)
  | central => exact hB.restrict_of_nonempty (hA.closed hw) hne
  | pc =>
      cases kindA with
      | absorbing => exact hB.restrict_to_binary hw hA (hne.mono Set.inter_subset_left)
      | central => exact hB.restrict_to_center hw hA (hne.mono Set.inter_subset_left)
      | pc => exact hA.restrict_to_pc_of_nonempty hw hB hne
      | linear => exact hA.elim
  | linear => exact hB.elim

theorem nonlinear_intersection_transport_or_empty [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    {kind kindA : ReductionKind} {A B : Set D}
    (hA : HasNonlinearType kindA w A) (hB : HasNonlinearType kind w B) :
    {a : A | a.val ∈ B} = ∅ ∨
      HasNonlinearType kind (restrictedOperation (hA.closed hw)) {a : A | a.val ∈ B} := by
  classical
  by_cases hne : (A ∩ B).Nonempty
  · exact Or.inr (nonlinear_intersection_transport_of_nonempty hw hA hB hne)
  · left
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨a, ha⟩
    exact hne ⟨a.val, a.property, ha⟩

theorem nonlinear_different_types_intersect [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    {kindA kindB : ReductionKind} {A B : Set D}
    (hA : HasNonlinearType kindA w A) (hAne : A.Nonempty)
    (hB : HasNonlinearType kindB w B) (hBne : B.Nonempty) (hne : kindA ≠ kindB) :
    (A ∩ B).Nonempty := by
  cases kindA with
  | absorbing =>
      cases kindB with
      | absorbing => exact (hne rfl).elim
      | central => exact hA.inter_center_nonempty hAne hB hBne
      | pc => simpa only [Set.inter_comm] using hB.inter_binary_nonempty hBne hw hA hAne
      | linear => exact hB.elim
  | central =>
      cases kindB with
      | absorbing => simpa only [Set.inter_comm] using hB.inter_center_nonempty hBne hA hAne
      | central => exact (hne rfl).elim
      | pc => simpa only [Set.inter_comm] using hB.inter_center_nonempty hBne hw hA hAne
      | linear => exact hB.elim
  | pc =>
      cases kindB with
      | absorbing => exact hA.inter_binary_nonempty hAne hw hB hBne
      | central => exact hA.inter_center_nonempty hAne hw hB hBne
      | pc => exact (hne rfl).elim
      | linear => exact hB.elim
  | linear => exact hA.elim

end ImpDichotomy.CSP.AlgebraicReductions
