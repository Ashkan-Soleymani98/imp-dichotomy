import ImpDichotomy.CSP.HomStructuralFamilies

/-!
# Simultaneous feasibility of a common binary absorbing hom-family
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D I : Type} [Fintype I] [Nonempty D] {A : I → Type} {r : ℕ}

theorem binary_hom_family_preimage_nonempty
    {w : (Fin r → D) → D} (v : ∀ i, (Fin r → A i) → A i)
    (f : ∀ i, OperationHom w (v i)) (hsurj : ∀ i, Function.Surjective (f i))
    (C : ∀ i, Set (A i)) (hCne : ∀ i, (C i).Nonempty)
    (term : AlgebraTerm r (Fin 2))
    (hterm : ∀ i, AbsorbsWith (v i) Set.univ (C i) term) :
    ∃ d, ∀ i, f i d ∈ C i := by
  classical
  have hfinite (S : Finset I) : ∃ d, ∀ i ∈ S, f i d ∈ C i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary D, by simp⟩
    | @insert i S hi ih =>
        obtain ⟨a, ha⟩ := ih
        obtain ⟨c, hc⟩ := hCne i
        obtain ⟨b, hb⟩ := hsurj i c
        refine ⟨term.eval w ![a, b], ?_⟩
        intro j hj
        rw [(f j).map_term]
        have heval : (fun q : Fin 2 => f j (![a, b] q)) = ![f j a, f j b] := by
          funext q
          fin_cases q <;> rfl
        rw [heval]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact binary_absorbsWith_right (hterm j) (Set.subset_univ _) (Set.mem_univ _)
            (hb.symm ▸ hc)
        · exact binary_absorbsWith_left (hterm j) (Set.subset_univ _) (ha j hj) (Set.mem_univ _)
  simpa only [Finset.mem_univ, forall_const] using hfinite Finset.univ

end ImpDichotomy.CSP.AlgebraicReductions
