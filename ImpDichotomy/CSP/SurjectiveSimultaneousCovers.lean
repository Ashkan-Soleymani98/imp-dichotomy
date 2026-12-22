import ImpDichotomy.CSP.SurjectiveCoverParents
import ImpDichotomy.CSP.SimultaneousCrucialCovers

/-!
# Simultaneously crucial covers retaining every source variable

First take an actual globally minimal positive unsatisfied count, then
adjoin unused parent copies before the actual T1 construction. Each
reduction has nonempty domains, so its status and the minimum are kept.
T1 keeps the variable type. Consequently every source variable still has
a copied occurrence, ensuring copied proper strategy steps stay proper.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X I : Type} [Fintype X] {A : X → Type} [∀ x, Finite (A x)] [Fintype I]
    {m r : ℕ} {P : System X A m} {w : ∀ x, (Fin r → A x) → A x}

theorem exists_surjective_simultaneously_crucial_cover_from_seed
    (D : I → ∀ x, Set (A x)) (hD : ∀ i x, (D i x).Nonempty)
    (seed : FiniteExpandedCover P w) (hseed : 0 < seed.unsatCount D) :
    ∃ C : NormalizedExpandedCover P w, Function.Surjective C.parent ∧
      0 < C.toFinite.unsatCount D ∧
      (∀ F : FiniteExpandedCover P w, 0 < F.unsatCount D → C.toFinite.unsatCount D ≤ F.unsatCount D) ∧
      ∀ i, C.system.restrictedSolutions (fun y => D i (C.parent y)) = ∅ →
        C.system.IsCrucial (fun y => w (C.parent y)) (fun y => D i (C.parent y)) := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀min⟩ := FiniteExpandedCover.exists_minimal_positive_unsatCount D seed hseed
  let C := C₀.withAllParents
  have hcount : C.unsatCount D = C₀.unsatCount D := C₀.withAllParents_unsatCount D hD
  have hCpos : 0 < C.unsatCount D := hcount.symm ▸ hC₀pos
  have hCmin : ∀ F : FiniteExpandedCover P w, 0 < F.unsatCount D → C.unsatCount D ≤ F.unsatCount D := by
    intro F hF
    rw [hcount]
    exact hC₀min F hF
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hCpos
  have hiEmpty := (C.mem_unsatIndices D i).mp hi
  obtain ⟨l, Q, hcover, hcr, hcompat⟩ := C.system.exists_crucial_expanded
    (fun y => w (C.parent y)) C.compatible (fun y => D i (C.parent y))
    (fun y => hD i (C.parent y)) hiEmpty
  let R : FiniteExpandedCover C.system (fun y => w (C.parent y)) := {
    Variables := C.Variables
    finite := C.finite
    parent := id
    count := l
    system := Q.system
    covering := hcover
    compatible := hcompat
  }
  let E : NormalizedExpandedCover P w := {
    Variables := C.Variables
    finite := C.finite
    decidableEq := inferInstance
    parent := C.parent
    count := l
    normalized := Q
    covering := C.covering.trans hcover
    compatible := hcompat
  }
  letI : ∀ j, DecidableEq (E.toFinite.system.constraint j).Index :=
    fun j => normalizedSystem_indexDecidableEq Q j
  have hEpos : 0 < E.toFinite.unsatCount D := by
    apply Finset.card_pos.mpr
    let j : Fin l := Classical.choice hcr.nonempty
    exact ⟨i, (E.toFinite.mem_unsatIndices D i).mpr (hcr.constraint j).unsatisfiable⟩
  have hEmin : ∀ F : FiniteExpandedCover P w, 0 < F.unsatCount D →
      E.toFinite.unsatCount D ≤ F.unsatCount D := by
    intro F hF
    exact (C.comp_unsatCount_le D R).trans (hCmin F hF)
  refine ⟨E, C₀.withAllParents_surjective, hEpos, hEmin, ?_⟩
  exact E.toFinite.crucial_all_unsat_of_minimal D Q.scope_injective hEmin i hcr

end ImpDichotomy.CSP.Heterogeneous
