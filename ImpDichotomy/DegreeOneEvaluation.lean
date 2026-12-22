import ImpDichotomy.SpanCriterion
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Degree-one evaluation vectors preserve affine identities of labels -/

namespace ImpDichotomy

open scoped Classical BigOperators

variable {X D : Type}

theorem boundedMonomial_one_cases (α : BoundedMonomial X 1) :
    α.val=0 ∨ ∃ x : X,α.val=Finsupp.single x 1 := by
  by_cases hz : α.val=0
  · exact Or.inl hz
  · obtain ⟨a,ha⟩ : ∃ a,α.val a≠0 := by
      by_contra hn
      apply hz
      ext a
      by_contra ha
      exact hn ⟨a,ha⟩
    have hamem := Finsupp.mem_support_iff.mpr ha
    have hdeg := α.property
    change (∑ x∈α.val.support,α.val x)≤1 at hdeg
    have ha_le : α.val a≤∑ x∈α.val.support,α.val x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hamem
    have ha1 : α.val a=1 := by omega
    have herase : (∑ x∈α.val.support.erase a,α.val x)=0 := by
      have hs := Finset.sum_erase_add α.val.support (fun x => α.val x) hamem
      dsimp only at hs
      omega
    right
    refine ⟨a,?_⟩
    ext b
    by_cases hb : b=a
    · subst b
      simpa only [Finsupp.single_eq_same] using ha1
    · have hb0 : α.val b=0 := by
        by_contra hn
        have hbmem : b∈α.val.support.erase a := Finset.mem_erase.mpr ⟨hb,Finsupp.mem_support_iff.mpr hn⟩
        have hble : α.val b≤∑ x∈α.val.support.erase a,α.val x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hbmem
        omega
      simp [Finsupp.single_apply,hb,hb0]

theorem evaluationVector_one_affine (label : D → ℚ) (φ ψ χ ζ : X → D)
    (h : ∀ x,label (φ x)=label (ψ x)+label (χ x)-label (ζ x)) :
    evaluationVector 1 label φ=evaluationVector 1 label ψ+evaluationVector 1 label χ-
      evaluationVector 1 label ζ := by
  funext α
  rcases boundedMonomial_one_cases α with hz | ⟨x,hx⟩
  · simp [evaluationVector,hz]
  · simpa [evaluationVector,hx] using h x

end ImpDichotomy
