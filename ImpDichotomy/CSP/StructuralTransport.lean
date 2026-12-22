import ImpDichotomy.CSP.NonlinearTransport
import ImpDichotomy.CSP.LinearTransport

/-!
# Faithful four-type intersection transport

The linear case uses the actual intersection of linear congruences and
the checked prime-product quotient theorem. Every central or PC
restriction has an actual witness in the nonempty branch. The total
theorem records the empty outcome separately.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E : Type} {r : ℕ}

def HasStructuralType (kind : ReductionKind) (w : (Fin r → D) → D) (B : Set D) : Prop :=
  match kind with
  | .absorbing => BinaryAbsorbs w Set.univ B
  | .central => IsCenter w B
  | .pc => IsPCSubuniverse w B
  | .linear => IsLinearSubuniverse w B

theorem HasStructuralType.closed {kind : ReductionKind} {w : (Fin r → D) → D} {B : Set D}
    (h : HasStructuralType kind w B) (hw : IsSpecialWeakNearUnanimity w) : IsSubuniverse w B := by
  cases kind with
  | absorbing => exact BinaryAbsorbs.closed h
  | central => exact IsCenter.closed h
  | pc => exact IsPCSubuniverse.closed hw.1.1 h
  | linear => exact h.1

theorem HasStructuralType.preimage_of_surjective [Finite D] [Finite E]
    {kind : ReductionKind} {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f : OperationHom wD wE) (hsurj : Function.Surjective f)
    (hw : IsSpecialWeakNearUnanimity wD) (hr : 2 ≤ r)
    {B : Set E} (hB : HasStructuralType kind wE B) : HasStructuralType kind wD (f ⁻¹' B) := by
  cases kind with
  | absorbing => exact hB.preimage f
  | central => exact hB.preimage f hsurj hw
  | pc => exact IsPCSubuniverse.preimage_of_surjective f hsurj hw hB
  | linear => exact hB.preimage f hr

theorem structural_intersection_transport_of_nonempty [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kind kindA : ReductionKind} {A B : Set D}
    (hA : HasStructuralType kindA w A) (hB : HasStructuralType kind w B)
    (hne : (A ∩ B).Nonempty) :
    HasStructuralType kind (restrictedOperation (hA.closed hw)) {a : A | a.val ∈ B} := by
  cases kind with
  | absorbing => exact hB.restrict_subalgebra (hA.closed hw)
  | central => exact hB.restrict_of_nonempty (hA.closed hw) hne
  | pc =>
      cases kindA with
      | absorbing => exact hB.restrict_to_binary hw hA (hne.mono Set.inter_subset_left)
      | central => exact hB.restrict_to_center hw hA (hne.mono Set.inter_subset_left)
      | pc => exact hA.restrict_to_pc_of_nonempty hw hB hne
      | linear => exact hB.restrict_to_linear hw hr hA (hne.mono Set.inter_subset_left)
  | linear => exact hB.restrict_subalgebra (hA.closed hw) hr

theorem structural_intersection_transport_or_empty [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kind kindA : ReductionKind} {A B : Set D}
    (hA : HasStructuralType kindA w A) (hB : HasStructuralType kind w B) :
    {a : A | a.val ∈ B} = ∅ ∨
      HasStructuralType kind (restrictedOperation (hA.closed hw)) {a : A | a.val ∈ B} := by
  classical
  by_cases hne : (A ∩ B).Nonempty
  · exact Or.inr (structural_intersection_transport_of_nonempty hw hr hA hB hne)
  · left
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨a, ha⟩
    exact hne ⟨a.val, a.property, ha⟩

theorem structural_different_types_intersect [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kindA kindB : ReductionKind} {A B : Set D}
    (hA : HasStructuralType kindA w A) (hAne : A.Nonempty)
    (hB : HasStructuralType kindB w B) (hBne : B.Nonempty) (hne : kindA ≠ kindB) :
    (A ∩ B).Nonempty := by
  cases kindA with
  | absorbing =>
      cases kindB with
      | absorbing => exact (hne rfl).elim
      | central => exact hA.inter_center_nonempty hAne hB hBne
      | pc => simpa only [Set.inter_comm] using hB.inter_binary_nonempty hBne hw hA hAne
      | linear => simpa only [Set.inter_comm] using hB.inter_binary_nonempty hr hBne hA hAne
  | central =>
      cases kindB with
      | absorbing => simpa only [Set.inter_comm] using hB.inter_center_nonempty hBne hA hAne
      | central => exact (hne rfl).elim
      | pc => simpa only [Set.inter_comm] using hB.inter_center_nonempty hBne hw hA hAne
      | linear => simpa only [Set.inter_comm] using hB.inter_center_nonempty hr hBne hA hAne
  | pc =>
      cases kindB with
      | absorbing => exact hA.inter_binary_nonempty hAne hw hB hBne
      | central => exact hA.inter_center_nonempty hAne hw hB hBne
      | pc => exact (hne rfl).elim
      | linear => simpa only [Set.inter_comm] using hB.inter_pc_nonempty hw hr hBne hA hAne
  | linear =>
      cases kindB with
      | absorbing => exact hA.inter_binary_nonempty hr hAne hB hBne
      | central => exact hA.inter_center_nonempty hr hAne hB hBne
      | pc => exact hA.inter_pc_nonempty hw hr hAne hB hBne
      | linear => exact (hne rfl).elim

end ImpDichotomy.CSP.AlgebraicReductions
