import ImpDichotomy.CSP.CongruenceIntersections
import ImpDichotomy.CSP.StableCoverSymmetry

/-!
# The actual least congruence strictly above an irreducible congruence

Intersect all actual strictly larger congruences.  The proved least
compatible stable cover lies in every such congruence, so the intersection
is still strictly larger than the original one.  This constructs the
unique congruence successor used in source9.13's binary branch; no chosen
minimal-congruence or uniqueness premise is supplied.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem congruence_lt_iff_pairs (c d : OperationCongruence w) :
    c < d ↔ congruencePairs c ⊂ congruencePairs d := by
  constructor
  · intro h
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨fun _ hab => h.le _ _ hab, ?_⟩
    intro heq
    apply h.ne
    apply OperationCongruence.ext
    intro a b
    exact Eq.to_iff (congrArg (fun R => (a, b) ∈ R) heq)
  · intro h
    apply lt_iff_le_and_ne.mpr
    refine ⟨fun a b hab => h.le (show (a, b) ∈ congruencePairs c from hab), ?_⟩
    intro heq
    exact h.ne (congrArg congruencePairs heq)

theorem congruencePairs_stable_of_le {c d : OperationCongruence w} (hcd : c ≤ d) :
    StableBinary (congruencePairs c) (congruencePairs d) := by
  constructor
  · intro a b a' haa' hab
    exact d.setoid.trans (d.setoid.symm (hcd _ _ haa')) hab
  · intro a b b' hbb' hab
    exact d.setoid.trans hab (hcd _ _ hbb')

theorem chosenStableCover_subset_congruence [Finite D]
    {c d : OperationCongruence w} (hc : IsIrreducibleCongruence c) (hcd : c < d) :
    chosenStableCover hc ⊆ congruencePairs d :=
  chosenStableCover_least hc (congruencePairs_compatible d)
    (congruencePairs_stable_of_le hcd.le) ((congruence_lt_iff_pairs c d).mp hcd)

def congruenceSuccessor (c : OperationCongruence w) : OperationCongruence w :=
  intersectCongruenceSet {d | c < d}

theorem congruenceSuccessor_le {c d : OperationCongruence w} (hcd : c < d) :
    congruenceSuccessor c ≤ d := fun _ _ hab => hab d hcd

theorem chosenStableCover_subset_successor [Finite D]
    {c : OperationCongruence w} (hc : IsIrreducibleCongruence c) :
    chosenStableCover hc ⊆ congruencePairs (congruenceSuccessor c) := by
  rintro ⟨a, b⟩ hab d hd
  exact chosenStableCover_subset_congruence hc hd hab

theorem congruenceSuccessor_strict [Finite D]
    {c : OperationCongruence w} (hc : IsIrreducibleCongruence c) : c < congruenceSuccessor c :=
  (congruence_lt_iff_pairs c _).mpr
    ((chosenStableCover_strict hc).trans_le (chosenStableCover_subset_successor hc))

theorem congruenceSuccessor_no_between {c d : OperationCongruence w} :
    ¬(c < d ∧ d < congruenceSuccessor c) := by
  rintro ⟨hcd, hd⟩
  exact (not_lt_of_ge (congruenceSuccessor_le hcd)) hd

theorem congruenceSuccessor_eq_of_minimal [Finite D]
    {c d : OperationCongruence w} (hc : IsIrreducibleCongruence c) (hcd : c < d)
    (hmin : ∀ e : OperationCongruence w, c < e → e ≤ d → d ≤ e) :
    congruenceSuccessor c = d :=
  le_antisymm (congruenceSuccessor_le hcd)
    (hmin _ (congruenceSuccessor_strict hc) (congruenceSuccessor_le hcd))

end ImpDichotomy.CSP.Relations
