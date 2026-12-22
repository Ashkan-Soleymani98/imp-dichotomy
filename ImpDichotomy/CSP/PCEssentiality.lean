import ImpDichotomy.CSP.PCFamilyPresentations
import ImpDichotomy.CSP.PCBinaryFactors

/-!
# PC restrictions have no subdirect essential relation of arity at least three

This proves Zhuk Corollary 7.13.3. Flatten the actual PC-congruence class
restrictions to a compatible PC subdirect product. Every binary constraint
on these quotient coordinates is satisfied by the desired class values:
choose an original omitted coordinate different from their two source
coordinates, and use its actual all-but-one witness. Binary decomposition
then gives a full original witness, contradicting essentiality.
-/

namespace ImpDichotomy.CSP.Relations

variable {I : Type} {A : I → Type}

structure RestrictionEssential (C : ∀ i, Set (A i)) (R : Set (∀ i, A i)) : Prop where
  no_full : ∀ row ∈ R, ¬ ∀ i, row i ∈ C i
  witness : ∀ i, ∃ row ∈ R, ∀ j, j ≠ i → row j ∈ C j

theorem exists_ne_two_of_card_ge_three [Fintype I] (hcard : 3 ≤ Fintype.card I) (i j : I) :
    ∃ k : I, k ≠ i ∧ k ≠ j := by
  classical
  have hlt : ({i, j} : Finset I).card < (Finset.univ : Finset I).card := by
    have hpair := Finset.card_le_two (a := i) (b := j)
    simpa only [Finset.card_univ] using (lt_of_le_of_lt hpair (by omega : 2 < Fintype.card I))
  by_contra hn
  have hsub : (Finset.univ : Finset I) ⊆ {i, j} := by
    intro k _
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · simp [hkj]
      · exact (hn ⟨k, hki, hkj⟩).elim
  exact (Nat.not_le_of_gt hlt) (Finset.card_le_card hsub)

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {r : ℕ}

theorem false_of_pc_restrictionEssential
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (C : ∀ i, Set (A i)) (hC : ∀ i, IsPCSubuniverse (w i) (C i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hsub : IsSubdirectRelation R) (hE : RestrictionEssential C R)
    (hcard : 3 ≤ Fintype.card I) : False := by
  classical
  let P := PCFamilyPresentation.ofSubuniverses w C hC
  let S := P.imageRelation R
  have hS := P.imageRelation_closed hR
  have hSsub := P.imageRelation_subdirect hsub
  have hSne : S.Nonempty := by
    have hpos : 0 < Fintype.card I := by omega
    letI : Nonempty I := Fintype.card_pos_iff.mp hpos
    obtain ⟨row, hrow, _⟩ := hE.witness (Classical.arbitrary I)
    exact ⟨P.tupleHom row, row, hrow, rfl⟩
  have hdecomp := pc_subdirect_binary_decomposable P.operation (P.special hw) P.no_binary P.no_center
    (fun q _ _ => Or.inl (P.polynomiallyComplete q)) hS hSne hSsub
  have hvalue : P.value ∈ S := by
    apply hdecomp
    intro q q'
    obtain ⟨k, hk, hk'⟩ := exists_ne_two_of_card_ge_three hcard q.1 q'.1
    obtain ⟨row, hrow, hrowC⟩ := hE.witness k
    refine ⟨P.tupleHom row, ⟨row, hrow, rfl⟩, ?_, ?_⟩
    · exact (P.mem_iff_quotients q.1 (row q.1)).mp (hrowC q.1 hk.symm) q.2
    · exact (P.mem_iff_quotients q'.1 (row q'.1)).mp (hrowC q'.1 hk'.symm) q'.2
  obtain ⟨row, hrow, hvalue⟩ := hvalue
  exact hE.no_full row hrow ((P.all_mem_iff row).mpr hvalue)

end ImpDichotomy.CSP.AlgebraicReductions
