import ImpDichotomy.CSP.MinimalAbsorbingReduction

/-!
# A next absorbing reduction from one specified domain

This is the single-variable form of the absorbing branch of Zhuk 9.2,
with the fixed-term minimality assertion of its absorbing 9.3 branch.
All other domains are initially left unrestricted; closure makes them
absorb themselves by the same binary term. Propagation and finite
minimization then produce the simultaneous one-consistent reduction.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [Fintype D] {r : ℕ}

theorem exists_minimal_absorbing_reduction_at (P : ScopedInstance X D)
    {w : (Fin r → D) → D} (A : Domains X D)
    (hs : (P.withDomains A).IsOneConsistent)
    (hA : ∀ y, IsSubuniverse w (A y : Set D))
    (hAne : ∀ y ∈ P.vars, (A y).Nonempty)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (x : X) (C : Finset D) (hCne : C.Nonempty)
    (hC : BinaryAbsorbs w (A x : Set D) (C : Set D)) :
    ∃ (term : AlgebraTerm r (Fin 2)) (G : Domains X D),
      G x ⊆ C ∧ (∀ y, G y ⊆ A y) ∧ (P.withDomains G).IsOneConsistent ∧
      (P.withDomains G).NonemptyDomains ∧
      (∀ y, IsSubuniverse w (G y : Set D)) ∧
      (∀ y, AbsorbsWith w (A y : Set D) (G y : Set D) term) ∧
      ∀ y ∈ P.vars, IsMinimalBinaryWith w (A y) (G y) term := by
  classical
  obtain ⟨term, hterm⟩ := hC.witness
  let B : Domains X D := fun y => if y = x then C else A y
  have hBA (y : X) : B y ⊆ A y := by
    dsimp only [B]
    split_ifs with hy
    · subst y
      exact hC.subset
    · exact Finset.Subset.refl _
  have hBclosed (y : X) : IsSubuniverse w (B y : Set D) := by
    dsimp only [B]
    split_ifs with hy
    · subst y
      exact hC.closed
    · exact hA y
  have hBne (y : X) (hy : y ∈ P.vars) : (B y).Nonempty := by
    dsimp only [B]
    split_ifs
    · exact hCne
    · exact hAne y hy
  have hBterm (y : X) : AbsorbsWith w (A y : Set D) (B y : Set D) term := by
    dsimp only [B]
    split_ifs with hy
    · subst y
      exact hterm
    · intro a ha _ _
      exact (hA y).term_mem term a ha
  obtain ⟨G, hGB, hGs, hGne, hGclosed, hGterm, hGmin⟩ :=
    P.exists_minimal_oneConsistent_absorbing_reduction A B term hs hA hBclosed
      hconstraints hBA hBne hBterm
  refine ⟨term, G, ?_, fun y => (hGB y).trans (hBA y), hGs, hGne, hGclosed,
    hGterm, hGmin⟩
  simpa only [B, if_pos rfl] using hGB x

end ImpDichotomy.CSP.ScopedInstance
