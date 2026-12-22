import ImpDichotomy.CSP.SplitCongruenceTables

/-! # Symmetry of the actual least compatible stable cover -/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D} [Finite D]

theorem chosenStableCover_symm {c : OperationCongruence w}
    (hc : IsIrreducibleCongruence c) {a b : D}
    (hab : (a, b) ∈ chosenStableCover hc) : (b, a) ∈ chosenStableCover hc := by
  let flipped : Set (D × D) := {p | (p.2, p.1) ∈ chosenStableCover hc}
  have hcompatible : CompatibleRelation w w flipped := by
    intro x y hxy
    exact chosenStableCover_compatible hc y x hxy
  have hstable : StableBinary (congruencePairs c) flipped := by
    constructor
    · intro x y x' hxx' hxy
      exact (chosenStableCover_stable hc).2 y x x' hxx' hxy
    · intro x y y' hyy' hxy
      exact (chosenStableCover_stable hc).1 y x y' hyy' hxy
  have hstrict : congruencePairs c ⊂ flipped := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      exact (chosenStableCover_strict hc).le (c.setoid.symm hxy)
    · intro heq
      apply (chosenStableCover_strict hc).ne
      apply Set.Subset.antisymm (chosenStableCover_strict hc).le
      rintro ⟨x, y⟩ hxy
      have h : (y, x) ∈ flipped := hxy
      rw [← heq] at h
      exact c.setoid.symm h
  exact chosenStableCover_least hc hcompatible hstable hstrict hab

end ImpDichotomy.CSP.Relations
