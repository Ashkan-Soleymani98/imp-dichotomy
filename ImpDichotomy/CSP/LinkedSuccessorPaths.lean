import ImpDichotomy.CSP.BinarySuccessorPathMatching
import ImpDichotomy.CSP.LinkedForkBinaryConstraints
import ImpDichotomy.CSP.NativeLinkedCongruences

/-!
# The binary T3 path argument from actual linked congruences

The source Case 1 equality of linked and coordinate forks derives both the
single endpoint congruence family and binary arity.  Consequently the
cover-row path argument requires neither as an additional premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

def linkedCongruence (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) (x : X) :
    OperationCongruence (w x) :=
  P.linkedCongruence (fun j => (F.critical j).meet_irreducible.closed) hk hcycle x

theorem congruence_eq_linkedCongruence (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (hlinked : ∀ j : Fin m, ∀ i : (P.constraint j).Index,
      P.LinkedPairs ((P.constraint j).scope i) ((P.constraint j).scope i) =
        coordinateFork (P.constraint j).relation i)
    (j : Fin m) (i : (P.constraint j).Index) :
    F.congruence ⟨j, i⟩ = F.linkedCongruence hk hcycle ((P.constraint j).scope i) := by
  apply OperationCongruence.ext
  intro a b
  exact (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) (hlinked j i))).symm

include F in
theorem binary_arguments_of_linked_forks
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin m, ∀ i : (P.constraint j).Index,
      P.LinkedPairs ((P.constraint j).scope i) ((P.constraint j).scope i) =
        coordinateFork (P.constraint j).relation i)
    (j : Fin m) (i i' : (P.constraint j).Index) (hii' : i ≠ i') :
    ∀ q, q = i ∨ q = i' := by
  obtain ⟨z, _, hz⟩ := F.binary_arguments_of_linked_eq j (hinj j) i (hlinked j i)
  rcases hz i' with hi' | hi'
  · exact (hii' hi'.symm).elim
  · exact fun q => (hz q).imp_right (fun h => h.trans hi'.symm)

theorem linked_successor_related_along_path
    (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin m, ∀ i : (P.constraint j).Index,
      P.LinkedPairs ((P.constraint j).scope i) ((P.constraint j).scope i) =
        coordinateFork (P.constraint j).relation i)
    (a b : ∀ x, A x) (ha : a ∈ P.Solutions)
    (hb : ∀ j : Fin m, (fun i => b ((P.constraint j).scope i)) ∈ F.constraintCover j)
    {x y : X} (path : ConstraintPath P x y) :
    (congruenceSuccessor (F.linkedCongruence hk hcycle x)).setoid.r (a x) (b x) ↔
      (congruenceSuccessor (F.linkedCongruence hk hcycle y)).setoid.r (a y) (b y) :=
  F.successor_related_along_path (F.linkedCongruence hk hcycle)
    (F.congruence_eq_linkedCongruence hk hcycle hlinked)
    (F.binary_arguments_of_linked_forks hinj hlinked) a b ha hb path

theorem linked_successor_related_of_anchor
    (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hlinked : ∀ j : Fin m, ∀ i : (P.constraint j).Index,
      P.LinkedPairs ((P.constraint j).scope i) ((P.constraint j).scope i) =
        coordinateFork (P.constraint j).relation i)
    (a b : ∀ x, A x) (ha : a ∈ P.Solutions)
    (hb : ∀ j : Fin m, (fun i => b ((P.constraint j).scope i)) ∈ F.constraintCover j)
    {x y : X} (path : ConstraintPath P x y) (hanchor : a x = b x) :
    (congruenceSuccessor (F.linkedCongruence hk hcycle y)).setoid.r (a y) (b y) :=
  F.successor_related_of_anchor (F.linkedCongruence hk hcycle)
    (F.congruence_eq_linkedCongruence hk hcycle hlinked)
    (F.binary_arguments_of_linked_forks hinj hlinked) a b ha hb path hanchor

end ImpDichotomy.CSP.Heterogeneous.ForkData
