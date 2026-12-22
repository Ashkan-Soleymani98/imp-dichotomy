import ImpDichotomy.CSP.BridgeRepairObstructions
import ImpDichotomy.CSP.LinearTransport

/-!
# General-arity repair for a linear coordinate quotient and nonlinear domain

A concrete failed-repair class is a linear subuniverse whenever its
actual coordinate congruence has linear quotient.  The proved mixed
intersection theorems force it to meet any nonempty absorbing, central,
or PC smaller domain.  Thus in this algebraic branch the reduced open
bridge gadget is satisfiable in arbitrary arity.

The coordinate-quotient hypothesis is explicit; it is not inferred from
unary projection fullness or from an arbitrary optimal bridge.
-/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {selected : Fin m} {i : (P.constraint selected).Index}
  {w : ∀ x, (Fin k → A x) → A x}
  {c : OperationCongruence (w ((P.constraint selected).scope i))}
  {D : ∀ x, Set (A x)}
  {δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))}

namespace ReducedRepairObstruction

variable (O : ReducedRepairObstruction P selected i w c D δ)

omit [DecidableEq X] in
theorem fiber_nonempty : (coordinateFiber (P.constraint selected).relation
    (fun q => O.assignment ((P.constraint selected).scope q)) i).Nonempty :=
  ⟨O.ambient, O.ambient_mem⟩

omit [DecidableEq X] in
theorem fiber_isLinear (hlinear : IsLinear c.quotientOperation) :
    IsLinearSubuniverse (w ((P.constraint selected).scope i))
      (coordinateFiber (P.constraint selected).relation
        (fun q => O.assignment ((P.constraint selected).scope q)) i) := by
  refine ⟨O.fiber_closed, ?_⟩
  intro a ha b hab
  rw [O.fiber_class] at ha ⊢
  exact c.setoid.trans ha (linearKernel_le c hlinear a b hab)

include O in
omit [DecidableEq X] in
theorem false_of_linear_quotient_nonlinear_domain
    [Finite (A ((P.constraint selected).scope i))]
    (hw : IsSpecialWeakNearUnanimity (w ((P.constraint selected).scope i))) (hk : 2 ≤ k)
    (hlinear : IsLinear c.quotientOperation)
    (hD : BinaryAbsorbs (w ((P.constraint selected).scope i)) Set.univ (D ((P.constraint selected).scope i)) ∨
      IsCenter (w ((P.constraint selected).scope i)) (D ((P.constraint selected).scope i)) ∨
      IsPCSubuniverse (w ((P.constraint selected).scope i)) (D ((P.constraint selected).scope i))) : False := by
  have hDne : (D ((P.constraint selected).scope i)).Nonempty :=
    ⟨O.assignment _, O.domains _⟩
  have hL := O.fiber_isLinear hlinear
  have hne : ((coordinateFiber (P.constraint selected).relation
      (fun q => O.assignment ((P.constraint selected).scope q)) i) ∩ D ((P.constraint selected).scope i)).Nonempty := by
    rcases hD with hB | hC | hPC
    · exact hL.inter_binary_nonempty hk O.fiber_nonempty hB hDne
    · exact hL.inter_center_nonempty hk O.fiber_nonempty hC hDne
    · exact hL.inter_pc_nonempty hw hk O.fiber_nonempty hPC hDne
  obtain ⟨b, hb, hbD⟩ := hne
  exact Set.disjoint_left.mp O.disjoint hb hbD

end ReducedRepairObstruction

theorem crucial_open_satisfiable_of_linear_quotient_nonlinear_domain
    [Finite (A ((P.constraint selected).scope i))]
    [Finite (∀ q, A ((P.constraint selected).scope q))]
    (hinj : Function.Injective (P.constraint selected).scope)
    (hR : IsMeetIrreducible (Relations.productOperation (fun q => w ((P.constraint selected).scope q)))
      (P.constraint selected).relation)
    (hsub : IsSubdirectRelation (P.constraint selected).relation)
    (hrect : RectangularAt (P.constraint selected).relation i)
    (hfork : coordinateFork (P.constraint selected).relation i = congruencePairs c)
    (hw : IsSpecialWeakNearUnanimity (w ((P.constraint selected).scope i))) (hk : 2 ≤ k)
    (hc : IsIrreducibleCongruence c) {B} (hB : IsOptimalBridge c B)
    (hlinear : IsLinear c.quotientOperation)
    (hD : BinaryAbsorbs (w ((P.constraint selected).scope i)) Set.univ (D ((P.constraint selected).scope i)) ∨
      IsCenter (w ((P.constraint selected).scope i)) (D ((P.constraint selected).scope i)) ∨
      IsPCSubuniverse (w ((P.constraint selected).scope i)) (D ((P.constraint selected).scope i)))
    (hcr : P.IsCrucialConstraint w D selected) :
    ((openSystem P selected i (coverAlignedBridge B (chosenStableCover hc))).restrictedSolutions
      (fun z => D (parent P selected i z))).Nonempty := by
  apply Set.nonempty_iff_ne_empty.mpr
  intro hempty
  obtain ⟨O⟩ := crucial_repair_obstruction_of_open_empty P selected i hinj hR hsub hrect hfork
    hw.1.1 hc hB D hcr hempty
  exact O.false_of_linear_quotient_nonlinear_domain hw hk hlinear hD

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion
