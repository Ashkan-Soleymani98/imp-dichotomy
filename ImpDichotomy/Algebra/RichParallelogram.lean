import ImpDichotomy.Algebra.RichAbelianGroup
import ImpDichotomy.Algebra.HeapBaseChange
import ImpDichotomy.Algebra.AffineWeakNearUnanimity

/-!
# The constructed rich relation is a parallelogram relation

Zhuk1501.04597 Claim 6.7.5: swapping the two pairs gives the inverse
completion identity, and the explicit base-change argument identifies
every neutral-element version of the operation. Hence the actual
quadrilateral relation is a+b=c+d in the constructed abelian group.
Compatibility and the checked affine special-WNU calculation then make
the original basic operation the sum of its inputs.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {k : ℕ} {T : Set (Fin 3 → D)}

theorem quadrilateral_swap_pairs {e a b c d : D}
    (h : quadrilateral T e a b c d) : quadrilateral T e c d a b := by
  obtain ⟨u, v, z, h1, h2, h3, h4⟩ := h
  exact ⟨v, u, z, h3, h4, h1, h2⟩

theorem richHeap_reverse (hT : StronglyRich T) (e a b d : D) :
    richHeap hT e (richHeap hT e a b d) d b = a :=
  richHeap_eq_of_mem hT (quadrilateral_swap_pairs (richHeap_spec hT e a b d))

theorem richHeap_base_change {w : (Fin k → D) → D}
    (hT : StronglyRich T) (hclosed : IsSubuniverse (powerOperation w) T)
    (hid : IsIdempotent w)
    (hfull : ∀ n : ℕ, ∀ S : Set (Fin n → D), 3 ≤ n → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ) (e a b c d : D) :
    richHeap hT e (richHeap hT e a b d) d c = richHeap hT e a b c :=
  heap_base_change_of_reflexive_full (richHeap hT e)
    (richHeap_left_neutral hT e) (richHeap_right_neutral hT e)
    (richHeap_commutative hT hclosed hid (fun S hS hc => hfull 3 S (by omega) hS hc) e)
    (richHeap_reverse hT e) (richHeap_map hT hclosed hid e) hfull a b c d

theorem quadrilateral_iff_add_eq {w : (Fin k → D) → D}
    (hT : StronglyRich T) (hclosed : IsSubuniverse (powerOperation w) T)
    (hid : IsIdempotent w)
    (hfull : ∀ n : ℕ, ∀ S : Set (Fin n → D), 3 ≤ n → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ) (e zero : D) :
    letI := richAddCommGroup hT hclosed hid hfull e zero
    ∀ a b c d : D, quadrilateral T e a b c d ↔ a + b = c + d := by
  letI := richAddCommGroup hT hclosed hid hfull e zero
  have hbase (a b d : D) : richHeap hT e a b d + d = a + b :=
    richHeap_base_change hT hclosed hid hfull e a b zero d
  intro a b c d
  constructor
  · intro hmem
    have heq := richHeap_eq_of_mem hT hmem
    have hsum := hbase a b d
    rw [heq] at hsum
    exact hsum.symm
  · intro hsum
    have heq : richHeap hT e a b d = c :=
      add_right_cancel ((hbase a b d).trans hsum)
    exact heq ▸ richHeap_spec hT e a b d

theorem rich_group_parallelogram_closed {w : (Fin k → D) → D}
    (hT : StronglyRich T) (hclosed : IsSubuniverse (powerOperation w) T)
    (hid : IsIdempotent w)
    (hfull : ∀ n : ℕ, ∀ S : Set (Fin n → D), 3 ≤ n → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ) (e zero : D) :
    letI := richAddCommGroup hT hclosed hid hfull e zero
    IsSubuniverse (powerOperation w) (parallelogramRelation (G := D)) := by
  letI := richAddCommGroup hT hclosed hid hfull e zero
  have heq : quadrilateralRelation T e = parallelogramRelation (G := D) := by
    ext a
    exact quadrilateral_iff_add_eq hT hclosed hid hfull e zero (a 0) (a 1) (a 2) (a 3)
  rw [← heq]
  exact quadrilateral_closed hclosed hid e

theorem rich_special_wnu_eq_sum {w : (Fin k → D) → D}
    (hT : StronglyRich T) (hclosed : IsSubuniverse (powerOperation w) T)
    (hw : IsSpecialWeakNearUnanimity w)
    (hfull : ∀ n : ℕ, ∀ S : Set (Fin n → D), 3 ≤ n → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ) (e zero : D) :
    letI := richAddCommGroup hT hclosed hw.1.1 hfull e zero
    w = sumOperation := by
  letI := richAddCommGroup hT hclosed hw.1.1 hfull e zero
  exact special_wnu_eq_sum_of_parallelogram hw
    (rich_group_parallelogram_closed hT hclosed hw.1.1 hfull e zero)

end ImpDichotomy.Algebra.OperationClone
