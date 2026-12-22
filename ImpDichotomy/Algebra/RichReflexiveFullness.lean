import ImpDichotomy.Algebra.RichTranslations
import ImpDichotomy.Algebra.RichParallelogram

/-!
# Full reflexive relations alongside a strongly rich WNU relation

Zhuk1501.04597 Lemma 6.3 is now unconditional: the rich ternary slice gives
transitive operation automorphisms, its orbit core is preserved, and the
checked homogeneous quotient argument forces total reflexive relations of
arity at least three to be full. This supplies the actual group construction
for an arbitrary WNU, without a simplicity or absorber hypothesis.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] [Nonempty D] {n m k : ℕ}

theorem reflexive_full_of_stronglyRich
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    {R : Set (Fin n → D)} (hn : 3 ≤ n) (hrich : StronglyRich R)
    (hR : IsSubuniverse (powerOperation w) R)
    {S : Set (Fin m → D)} (hm : 3 ≤ m) (hrefl : TotallyReflexive S)
    (hS : IsSubuniverse (powerOperation w) S) : S = Set.univ := by
  obtain ⟨T, hT, hclosed⟩ := exists_stronglyRich_ternary_slice hn hrich hR hw.1
  exact reflexive_full_of_transitive_operationAutomorphisms hw hk
    (rich_transitive_automorphisms hT hw.1 hclosed) hm hS hrefl

theorem exists_group_preserving_parallelogram_of_stronglyRich
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    {R : Set (Fin n → D)} (hn : 3 ≤ n) (hrich : StronglyRich R)
    (hR : IsSubuniverse (powerOperation w) R) :
    ∃ group : AddCommGroup D, letI := group;
      IsSubuniverse (powerOperation w) (parallelogramRelation (G := D)) := by
  have hfull : ∀ m : ℕ, ∀ S : Set (Fin m → D), 3 ≤ m → TotallyReflexive S →
      IsSubuniverse (powerOperation w) S → S = Set.univ := by
    intro m S hm hrefl hclosed
    exact reflexive_full_of_stronglyRich hw hk hn hrich hR hm hrefl hclosed
  obtain ⟨T, hT, hclosed⟩ := exists_stronglyRich_ternary_slice hn hrich hR hw.1
  let zero : D := Classical.arbitrary D
  refine ⟨richAddCommGroup hT hclosed hw.1 hfull zero zero, ?_⟩
  exact rich_group_parallelogram_closed hT hclosed hw.1 hfull zero zero

theorem exists_abelian_sum_of_stronglyRich_special_wnu
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    {R : Set (Fin n → D)} (hn : 3 ≤ n) (hrich : StronglyRich R)
    (hR : IsSubuniverse (powerOperation w) R) :
    ∃ group : AddCommGroup D, letI := group; w = sumOperation := by
  obtain ⟨group, hclosed⟩ := exists_group_preserving_parallelogram_of_stronglyRich hw.1 hk hn hrich hR
  letI := group
  exact ⟨group, special_wnu_eq_sum_of_parallelogram hw hclosed⟩

end ImpDichotomy.Algebra.OperationClone
