import ImpDichotomy.CSP.LinearFiberRepair
import ImpDichotomy.CSP.CongruenceSuccessors

/-!
# General-arity repair below the actual linear kernel

A least stable cover lies in every strictly larger congruence.  When the
selected fork lies strictly below the actual linear kernel, its ambient
repair pair is therefore in that kernel.  A linear smaller domain is
kernel-saturated, so the repair already belongs to the smaller domain.
The strict congruence comparison is retained explicitly.
-/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {selected : Fin m} {i : (P.constraint selected).Index}
  {w : ∀ x, (Fin k → A x) → A x}
  {c : OperationCongruence (w ((P.constraint selected).scope i))}
  [Finite (A ((P.constraint selected).scope i))]
  {D : ∀ x, Set (A x)}

omit [DecidableEq X] in
theorem ReducedRepairObstruction.false_of_linear_domain_lt_kernel
    (hc : IsIrreducibleCongruence c)
    (O : ReducedRepairObstruction P selected i w c D (chosenStableCover hc))
    (hlt : c < linearKernel (w ((P.constraint selected).scope i)))
    (hD : IsLinearSubuniverse (w ((P.constraint selected).scope i)) (D ((P.constraint selected).scope i))) :
    False := by
  have hpair := chosenStableCover_subset_congruence hc hlt O.ambient_pair
  have hmem := hD.2 (O.assignment _) (O.domains _) O.ambient hpair
  exact Set.disjoint_left.mp O.disjoint O.ambient_mem hmem

theorem crucial_open_satisfiable_of_linear_domain_lt_kernel
    [Finite (∀ q, A ((P.constraint selected).scope q))]
    (hinj : Function.Injective (P.constraint selected).scope)
    (hR : IsMeetIrreducible (Relations.productOperation (fun q => w ((P.constraint selected).scope q)))
      (P.constraint selected).relation)
    (hsub : IsSubdirectRelation (P.constraint selected).relation)
    (hrect : RectangularAt (P.constraint selected).relation i)
    (hfork : coordinateFork (P.constraint selected).relation i = congruencePairs c)
    (hw : IsIdempotent (w ((P.constraint selected).scope i)))
    (hc : IsIrreducibleCongruence c) {B} (hB : IsOptimalBridge c B)
    (hlt : c < linearKernel (w ((P.constraint selected).scope i)))
    (hD : IsLinearSubuniverse (w ((P.constraint selected).scope i)) (D ((P.constraint selected).scope i)))
    (hcr : P.IsCrucialConstraint w D selected) :
    ((openSystem P selected i (coverAlignedBridge B (chosenStableCover hc))).restrictedSolutions
      (fun z => D (parent P selected i z))).Nonempty := by
  apply Set.nonempty_iff_ne_empty.mpr
  intro hempty
  obtain ⟨O⟩ := crucial_repair_obstruction_of_open_empty P selected i hinj hR hsub hrect hfork
    hw hc hB D hcr hempty
  exact O.false_of_linear_domain_lt_kernel hc hlt hD

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion
