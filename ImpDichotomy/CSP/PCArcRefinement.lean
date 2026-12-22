import ImpDichotomy.CSP.TreePC
import ImpDichotomy.CSP.TreePropagation
import ImpDichotomy.CSP.ReductionStrategy

/-!
# Nonempty PC arc refinement from actual propagation-tree feasibility

Finite propagation retains a concrete defining tree for every output
domain. Feasibility of each such tree gives nonempty output domains.
The actual PC projection theorem makes each output a PC subuniverse of
the original current algebra. Both obstruction-freedom guards concern
that original algebra; no heredity to linear classes is used.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem exists_pc_arc_refinement_of_tree_feasible
    (P : ScopedInstance X D) (A H : ClosedDomains (X := X) w) (hAH : A.subset H)
    (hw : IsSpecialWeakNearUnanimity w)
    (honeA : (P.withDomains A.domains).IsOneConsistent)
    (hno : ∀ x∈P.vars,NoProperBinaryAbsorber (A.operation x) ∧ NoProperCenter (A.operation x))
    (hPC : ∀ x∈P.vars,IsPCSubuniverse (A.operation x) (A.relative H x))
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (htrees : ∀ x∈P.vars,∀ T : PropagationTree P x,∃ a,T.Accepts H.domains a) :
    ∃ G : ClosedDomains (X := X) w,H.subset G ∧ HasReductionType P .pc A G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains := by
  classical
  obtain ⟨F,hsub,hone,_⟩:=P.exists_greatest_tree_supported_domains H.domains
  let G : ClosedDomains (X := X) w:=
    ⟨F.domains H.domains,fun x => (F x).values_closed H.closed htables⟩
  have hne : (P.withDomains G.domains).NonemptyDomains := by
    intro x hx
    obtain ⟨a,ha⟩:=htrees x hx (F x)
    exact ⟨a,(PropagationTree.mem_values H.domains (F x) a).mpr ha⟩
  refine ⟨G,hsub,⟨fun x => (hsub x).trans (hAH x),?_⟩,hone,hne⟩
  intro x hx
  refine ⟨(hno x hx).1,(hno x hx).2,?_⟩
  have hp:=(F x).accepts_isPC_of_nonempty hw A.domains H.domains honeA A.closed hAH
    hPC hno htables hx (htrees x hx (F x))
  simpa only [G,ClosedDomains.relative,PropagationFamily.domains,PropagationTree.mem_values] using hp

end ImpDichotomy.CSP.ScopedInstance
