import ImpDichotomy.CSP.PCArcRefinement
import ImpDichotomy.CSP.MinimalCentralPCReduction
import ImpDichotomy.CSP.InitialStrategies

/-! # Minimal PC refinement after concrete nonempty tree propagation

Once tree propagation supplies a supported nonempty PC family, the
checked source9.3 minimization theorem applies to the actual initial
strategy on the current instance. Cycle consistency and feasible nullary
constraints remain explicit. No global PC-restricted solution is assumed.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D}

theorem exists_minimal_pc_arc_refinement_of_tree_feasible
    (P : ScopedInstance (Fin n) D) (A H : ClosedDomains (X := Fin n) w) (hAH : A.subset H)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (honeA : (P.withDomains A.domains).IsOneConsistent)
    (hno : ∀ x∈P.vars,NoProperBinaryAbsorber (A.operation x) ∧ NoProperCenter (A.operation x))
    (hPC : ∀ x∈P.vars,IsPCSubuniverse (A.operation x) (A.relative H x))
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : (P.withDomains A.domains).IsCycleConsistent) (hnull : P.NullaryFeasible)
    (htrees : ∀ x∈P.vars,∀ T : PropagationTree P x,∃ a,T.Accepts H.domains a) :
    ∃ G : ClosedDomains (X := Fin n) w,H.subset G ∧ IsMinimalReductionOfType P .pc A G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains := by
  obtain ⟨B,hHB,htype,honeB,hneB⟩:=P.exists_pc_arc_refinement_of_tree_feasible A H hAH
    hw honeA hno hPC htables htrees
  have hneA : (P.withDomains A.domains).NonemptyDomains := by
    intro x hx
    obtain ⟨a,ha⟩:=hneB x hx
    exact ⟨a,htype.1 x ha⟩
  let S : ReductionStrategy (P.withDomains A.domains) w:=
    (P.withDomains A.domains).initialStrategy A rfl honeA hneA hnull
  obtain ⟨G,hGB,hmin,honeG,hneG⟩:=S.exists_minimal_central_pc_reduction hw hr htables hcycle (kind := .pc)
    B htype honeB hneB (by decide : ReductionKind.pc≠.absorbing) (by decide : ReductionKind.pc≠.linear)
  exact ⟨G,fun x => (hGB x).trans (hHB x),hmin,honeG,hneG⟩

end ImpDichotomy.CSP.ScopedInstance
