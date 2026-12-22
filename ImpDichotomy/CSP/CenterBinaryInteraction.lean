import ImpDichotomy.CSP.CenterTransport

/-!
# A nonempty binary absorber intersects every nonempty center

This is case 6 of Zhuk Lemma 7.29. If the partner rows differ on the
absorber, one partner coordinate gives a proper smaller subalgebra that
still meets the absorber and contains the center. Otherwise the common
partner row is binary absorbing by the original binary term and hence
is full. The induction is on the actual finite carrier cardinality.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} {r : ℕ}

theorem BinaryAbsorbs.restrict_subalgebra {w : (Fin r → D) → D} {B A : Set D}
    (hB : BinaryAbsorbs w Set.univ B) (hA : IsSubuniverse w A) :
    BinaryAbsorbs (restrictedOperation hA) Set.univ {a : A | a.val ∈ B} := by
  obtain ⟨term, ht⟩ := hB.witness
  refine ⟨Set.subset_univ _, isSubuniverse_univ _, ?_, term, ?_⟩
  · intro a ha
    exact hB.closed (fun i => (a i).val) ha
  · intro a _ j hj
    change (term.eval (restrictedOperation hA) a).val ∈ B
    rw [eval_restrictedOperation]
    exact ht (fun i => (a i).val) (fun _ => Set.mem_univ _) j hj

theorem center_inter_binary_of_equal_rows {w : (Fin r → D) → D}
    {B C : Set D} (hB : BinaryAbsorbs w Set.univ B) (hBne : B.Nonempty)
    (hC : IsCenter w C) (hCne : C.Nonempty) (witness : CenterWitness w C)
    (hrows : ∀ a ∈ B, ∀ b ∈ B, ∀ z,
      (a, z) ∈ witness.relation ↔ (b, z) ∈ witness.relation) :
    (B ∩ C).Nonempty := by
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨c, hc⟩ := hCne
  obtain ⟨term, ht⟩ := hB.witness
  let F : Set witness.carrier := {z | (b, z) ∈ witness.relation}
  have hFne : F.Nonempty := witness.subdirect.1 b
  have hFclosed : IsSubuniverse witness.operation F := by
    intro a ha
    have h := witness.compatible (fun _ => b) a ha
    simpa only [hC.1.1.1 b] using h
  have hleft : term.eval w ![b, c] ∈ B :=
    binary_absorbsWith_left ht (Set.subset_univ _) hb (Set.mem_univ _)
  have hright : term.eval w ![c, b] ∈ B :=
    binary_absorbsWith_right ht (Set.subset_univ _) (Set.mem_univ _) hb
  have hbinary : AbsorbsWith witness.operation Set.univ F term := by
    intro a _ j hj
    fin_cases j
    · have hrel : ∀ i : Fin 2, ((![c, b] : Fin 2 → D) i, a i) ∈ witness.relation := by
        intro i
        fin_cases i
        · exact (witness.mem_iff c).mp hc (a 0)
        · exact hj 1 (by decide)
      exact (hrows _ hright b hb _).mp (witness.compatible.term_mem term ![c, b] a hrel)
    · have hrel : ∀ i : Fin 2, ((![b, c] : Fin 2 → D) i, a i) ∈ witness.relation := by
        intro i
        fin_cases i
        · exact hj 0 (by decide)
        · exact (witness.mem_iff c).mp hc (a 1)
      exact (hrows _ hleft b hb _).mp (witness.compatible.term_mem term ![b, c] a hrel)
  have hfull : F = Set.univ := witness.no_binary_absorber F hFne
    ⟨Set.subset_univ _, isSubuniverse_univ _, hFclosed, term, hbinary⟩
  refine ⟨b, hb, (witness.mem_iff b).mpr ?_⟩
  intro z
  have hz : z ∈ F := hfull.symm ▸ Set.mem_univ z
  exact hz

private theorem center_inter_binary_aux (n : ℕ) :
    ∀ (D : Type) [Fintype D] (w : (Fin r → D) → D) (B C : Set D),
      Fintype.card D = n → BinaryAbsorbs w Set.univ B → B.Nonempty →
      IsCenter w C → C.Nonempty → (B ∩ C).Nonempty := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro D instD w B C hcard hB hBne hC hCne
      obtain ⟨hw, ⟨witness⟩⟩ := hC
      letI : Fintype witness.carrier := witness.finite
      have hC : IsCenter w C := ⟨hw, ⟨witness⟩⟩
      by_cases hrows : ∀ a ∈ B, ∀ b ∈ B, ∀ z,
          (a, z) ∈ witness.relation ↔ (b, z) ∈ witness.relation
      · exact center_inter_binary_of_equal_rows hB hBne hC hCne witness hrows
      · have hbad : ∃ a ∈ B, ∃ b ∈ B, ∃ z,
            (a, z) ∈ witness.relation ∧ (b, z) ∉ witness.relation := by
          by_contra hn
          apply hrows
          intro a ha b hb z
          constructor
          · intro haz
            by_contra hbz
            exact hn ⟨a, ha, b, hb, z, haz, hbz⟩
          · intro hbz
            by_contra haz
            exact hn ⟨b, hb, a, ha, z, hbz, haz⟩
        obtain ⟨a, haB, b, _, z, haz, hbz⟩ := hbad
        let A : Set D := {d | (d, z) ∈ witness.relation}
        have hA : IsSubuniverse w A := by
          intro d hd
          have h := witness.compatible d (fun _ => z) hd
          simpa only [witness.special.1.1 z] using h
        letI : Fintype A := Fintype.ofFinite _
        have hltD : Fintype.card A < Fintype.card D :=
          Fintype.card_lt_of_injective_of_notMem (fun d : A => d.val) Subtype.val_injective
            (b := b) (by rintro ⟨d, hd⟩; exact hbz (hd ▸ d.property))
        have hlt : Fintype.card A < n := hltD.trans_eq hcard
        have hCsub : C ⊆ A := fun d hd => (witness.mem_iff d).mp hd z
        obtain ⟨c, hc⟩ := hCne
        have hCAne : (A ∩ C).Nonempty := ⟨c, hCsub hc, hc⟩
        have hC' : IsCenter (restrictedOperation hA) {d : A | d.val ∈ C} :=
          hC.restrict_of_nonempty hA hCAne
        have hB' := hB.restrict_subalgebra hA
        have hB'ne : ({d : A | d.val ∈ B} : Set A).Nonempty := ⟨⟨a, haz⟩, haB⟩
        have hC'ne : ({d : A | d.val ∈ C} : Set A).Nonempty := ⟨⟨c, hCsub hc⟩, hc⟩
        obtain ⟨d, hdB, hdC⟩ := ih (Fintype.card A) hlt A (restrictedOperation hA)
          {d : A | d.val ∈ B} {d : A | d.val ∈ C} rfl hB' hB'ne hC' hC'ne
        exact ⟨d.val, hdB, hdC⟩

/-- Source 7.29, binary-absorbing/central interaction case. -/
theorem BinaryAbsorbs.inter_center_nonempty [Fintype D]
    {w : (Fin r → D) → D} {B C : Set D}
    (hB : BinaryAbsorbs w Set.univ B) (hBne : B.Nonempty)
    (hC : IsCenter w C) (hCne : C.Nonempty) : (B ∩ C).Nonempty :=
  center_inter_binary_aux (Fintype.card D) D w B C rfl hB hBne hC hCne

end ImpDichotomy.CSP.AlgebraicReductions
