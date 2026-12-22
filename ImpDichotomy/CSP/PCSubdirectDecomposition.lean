import ImpDichotomy.CSP.BinaryRelationDecomposition
import ImpDichotomy.CSP.PCFullProjectionObstruction

/-!
# Binary decomposition of PC subdirect products

This proves the arity induction in Zhuk Lemma 7.13. All but at most one
coordinate are PC; the literal absorber and center exclusions hold on
every coordinate. A proper binary projection determines its PC coordinate,
which can be deleted and reconstructed. If every distinct binary
projection is full, the induction makes every deletion projection full;
the proved PC full-projection obstruction then rules out a proper relation.
No decomposition or product-classification theorem is assumed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} {A : I → Type} {r : ℕ}

def AtMostOneNonPC (w : ∀ i, (Fin r → A i) → A i) : Prop :=
  ∀ i j, i ≠ j → PolynomiallyComplete (w i) ∨ PolynomiallyComplete (w j)

theorem AtMostOneNonPC.exists_two_pc [Fintype I]
    {w : ∀ i, (Fin r → A i) → A i} (hpc : AtMostOneNonPC w)
    (hcard : 3 ≤ Fintype.card I) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ PolynomiallyComplete (w i) ∧ PolynomiallyComplete (w j) := by
  classical
  have hle : Fintype.card (Fin 3) ≤ Fintype.card I := by simpa using hcard
  let e : Fin 3 ↪ I := Classical.choice (Function.Embedding.nonempty_of_card_le hle)
  have h01 : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
  have h02 : e 0 ≠ e 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
  have h12 : e 1 ≠ e 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (e.injective h)
  by_cases h0 : PolynomiallyComplete (w (e 0))
  · rcases hpc (e 1) (e 2) h12 with h1 | h2
    · exact ⟨e 0, e 1, e 2, h01, h02, h12, h0, h1⟩
    · exact ⟨e 0, e 2, e 1, h02, h01, h12.symm, h0, h2⟩
  · exact ⟨e 1, e 2, e 0, h12, h01.symm, h02.symm,
      (hpc (e 0) (e 1) h01).resolve_left h0,
      (hpc (e 0) (e 2) h02).resolve_left h0⟩

private theorem pc_binaryDecomposable_aux (n : ℕ) :
    ∀ (I : Type) [Fintype I] (A : I → Type) [∀ i, Fintype (A i)]
      (w : ∀ i, (Fin r → A i) → A i) (R : Set (∀ i, A i)),
      Fintype.card I = n → (∀ i, IsSpecialWeakNearUnanimity (w i)) →
      (∀ i, NoProperBinaryAbsorber (w i)) → (∀ i, NoProperCenter (w i)) →
      AtMostOneNonPC w → IsSubuniverse (Relations.productOperation w) R →
      R.Nonempty → IsSubdirectRelation R → IsBinaryDecomposable R := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro I instI A instA w R hcard hw hno hnc hpc hR hne hsub
      by_cases hsmall : Fintype.card I ≤ 2
      · exact binaryDecomposable_of_card_le_two hne hsmall
      have hlarge : 3 ≤ Fintype.card I := by omega
      have hproject (q : I) : IsBinaryDecomposable (projectRelation R (Finset.univ.erase q)) := by
        let S := Finset.univ.erase q
        have hlt : Fintype.card S < n := by
          rw [Fintype.card_coe]
          have h := Finset.card_erase_lt_of_mem (Finset.mem_univ q)
          simpa only [Finset.card_univ, hcard] using h
        apply ih (Fintype.card S) hlt S (fun i : S => A i.val)
          (fun i : S => w i.val) (projectRelation R S) rfl
          (fun i => hw i.val) (fun i => hno i.val) (fun i => hnc i.val)
        · intro i j hij
          exact hpc i.val j.val (fun h => hij (Subtype.ext h))
        · exact projectRelation_closed w hR S
        · exact hne.image (restrictTuple S)
        · exact hsub.project S
      by_cases hfull : ∀ i j, i ≠ j → binaryProjection R i j = Set.univ
      · have hdelete : HasFullDeletionProjections R := by
          intro q
          have hprojFull := projection_eq_univ_of_full_binary hsub hfull
            (Finset.univ.erase q) (hproject q)
          apply Set.eq_univ_of_forall
          intro a
          have hmem : restrictTuple (Finset.univ.erase q) a ∈
              projectRelation R (Finset.univ.erase q) := hprojFull.symm ▸ Set.mem_univ _
          obtain ⟨b, hb, hba⟩ := hmem
          exact ⟨b, hb, fun i hi => congrFun hba ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩⟩
        have hRuniv : R = Set.univ := by
          by_contra hproper
          obtain ⟨i, j, k, hij, hik, hjk, hpci, hpcj⟩ := hpc.exists_two_pc hlarge
          exact false_of_full_deletions_two_pc_coordinates w hw hR hproper hdelete
            i j k hij hik hjk hpci hpcj (hno i) (hno j) hnc
        intro a _
        exact hRuniv.symm ▸ Set.mem_univ a
      · push_neg at hfull
        obtain ⟨i, j, hij, hproperPair⟩ := hfull
        have hpair := binaryProjection_compatible w hR i j
        have hpairSub := hsub.binaryProjection i j
        rcases hpc i j hij with hpci | hpcj
        · have hfun := pc_subdirect_functional_of_proper (hw i) (hw j) hpci (hno i) (hnc j)
            hpair hpairSub hproperPair
          apply binaryDecomposable_of_functional_pair j i hij.symm (Finset.univ.erase i)
            (by intro q; simp) (hproject i)
          intro x y y' hy hy'
          obtain ⟨a, ha, haj, hai⟩ := hy
          obtain ⟨b, hb, hbj, hbi⟩ := hy'
          exact (hfun x).unique ⟨a, ha, hai, haj⟩ ⟨b, hb, hbi, hbj⟩
        · have hfun := (pc_right_subdirect_functional_or_full (hw i) (hw j) hpcj (hno j) (hnc i)
            hpair hpairSub).resolve_right hproperPair
          apply binaryDecomposable_of_functional_pair i j hij (Finset.univ.erase j)
            (by intro q; simp) (hproject j)
          intro x y y' hy hy'
          exact (hfun x).unique hy hy'

/-- The binary-decomposition conclusion of source Lemma 7.13, with an
invariant formulation of "all but at most one coordinate are PC". -/
theorem pc_subdirect_binary_decomposable [Fintype I] [∀ i, Fintype (A i)]
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    (hno : ∀ i, NoProperBinaryAbsorber (w i)) (hnc : ∀ i, NoProperCenter (w i))
    (hpc : AtMostOneNonPC w) {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (Relations.productOperation w) R)
    (hne : R.Nonempty) (hsub : IsSubdirectRelation R) : IsBinaryDecomposable R :=
  pc_binaryDecomposable_aux (Fintype.card I) I A w R rfl hw hno hnc hpc hR hne hsub

end ImpDichotomy.CSP.AlgebraicReductions
