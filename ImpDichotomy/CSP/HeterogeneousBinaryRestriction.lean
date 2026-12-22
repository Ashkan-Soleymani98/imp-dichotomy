import ImpDichotomy.CSP.RelationStructuralRestrictions

/-!
# A common binary absorber meets an actual heterogeneous subdirect relation

This is Zhuk Lemma 7.5 with different coordinate carriers and operations.
The finite fold combines two actual relation tuples at every step. No
local-consistency predicate is substituted for actual subdirectness.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} {r : ℕ}

theorem binary_product_restriction_nonempty
    (w : ∀ i, (Fin r → A i) → A i) (term : AlgebraTerm r (Fin 2))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hRne : R.Nonempty) (hsub : IsSubdirectRelation R)
    (C : ∀ i, Set (A i)) (hCne : ∀ i, (C i).Nonempty)
    (hterm : ∀ i, AbsorbsWith (w i) Set.univ (C i) term) :
    ∃ row ∈ R, ∀ i, row i ∈ C i := by
  classical
  have hfinite (S : Finset I) : ∃ row ∈ R, ∀ i ∈ S, row i ∈ C i := by
    induction S using Finset.induction_on with
    | empty =>
        obtain ⟨row, hrow⟩ := hRne
        exact ⟨row, hrow, by simp⟩
    | @insert i S hi ih =>
        obtain ⟨a, ha, haC⟩ := ih
        obtain ⟨c, hc⟩ := hCne i
        obtain ⟨b, hb, hbi⟩ := hsub i c
        let row := term.eval (Relations.productOperation w) ![a, b]
        have hrow : row ∈ R := by
          apply hR.term_mem term
          intro j
          fin_cases j
          · exact ha
          · exact hb
        have heval (j : I) : row j = term.eval (w j) ![a j, b j] := by
          have h := (productCoordinateHom w j).map_term term ![a, b]
          convert h using 1
          apply congrArg (fun args => term.eval (w j) args)
          funext q
          fin_cases q <;> rfl
        refine ⟨row, hrow, ?_⟩
        intro j hj
        rw [heval]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · apply binary_absorbsWith_right (hterm j) (Set.subset_univ _) (Set.mem_univ _)
          exact hbi.symm ▸ hc
        · exact binary_absorbsWith_left (hterm j) (Set.subset_univ _) (haC j hj) (Set.mem_univ _)
  simpa only [Finset.mem_univ, forall_const] using hfinite Finset.univ

end ImpDichotomy.CSP.AlgebraicReductions
