import ImpDichotomy.CSP.BridgeInsertionReducedBinary
import ImpDichotomy.CSP.ConstraintTupleExtensions

/-!
# Cruciality supplies all reduced witnesses for a binary bridge gadget

The finite critical table constructs its actual least compatible cover.
The simultaneous weaker-constraint solution in cruciality satisfies that
cover.  The proved binary reduced repair then constructs all three fresh
values inside their prescribed smaller domains.
-/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  (P : System X A m) [∀ q, DecidableEq (P.constraint q).Index]
  (selected : Fin m) (i : (P.constraint selected).Index)
  {w : ∀ x, (Fin k → A x) → A x}
  {c : OperationCongruence (w ((P.constraint selected).scope i))}
  [Finite (A ((P.constraint selected).scope i))]
  [Finite (∀ q, A ((P.constraint selected).scope q))]
  {B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
    (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))}

theorem crucial_binary_open_restricted_solution
    (hinj : Function.Injective (P.constraint selected).scope)
    (hR : IsMeetIrreducible (Relations.productOperation (fun q => w ((P.constraint selected).scope q)))
      (P.constraint selected).relation)
    (hsub : IsSubdirectRelation (P.constraint selected).relation)
    (hfork : coordinateFork (P.constraint selected).relation i = congruencePairs c)
    (hc : IsIrreducibleCongruence c) (hB : IsOptimalBridge c B)
    (j : (P.constraint selected).Index) (hij : i ≠ j) (hcover : ∀ q, q = i ∨ q = j)
    (D : ∀ x, Set (A x)) (hone : P.IsOneConsistentOn D)
    (hcr : P.IsCrucialConstraint w D selected) :
    ((openSystem P selected i (coverAlignedBridge B (chosenStableCover hc))).restrictedSolutions
      (fun z => D (parent P selected i z))).Nonempty := by
  classical
  obtain ⟨S, hS, hstrict, hleast⟩ := hR.exists_cover
  obtain ⟨a, ha, haD⟩ := hcr.weakened_solution
  letI (x : X) : Nonempty (A x) := ⟨a x⟩
  have haS : (fun q => a ((P.constraint selected).scope q)) ∈ S :=
    ha.2 ((P.constraint selected).withRelation S) hS
      ((P.constraint selected).withRelation_weakerThan_of_strict hinj hstrict)
  obtain ⟨b, _, hsol⟩ := binary_open_restricted_solution_of_least_cover P selected i
    hinj hR.closed hsub hfork hc hB j hij hcover D hone hleast a haD ha.1 haS
  exact ⟨extend P selected i a b (a ((P.constraint selected).scope i)) b, hsol⟩

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion
