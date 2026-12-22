import ImpDichotomy.CSP.PCHistoryFeasibility
import ImpDichotomy.CSP.StrategyTreeRelations
import ImpDichotomy.CSP.StructuralDomainIntersections

/-!
# Literal propagation-tree feasibility through non-PC cleanup histories

Initial one-consistency of the PC candidate supplies a solution on every
actual propagation tree. The checked tree-relation adapter supplies
subdirect solution relations at every stage of the displayed strategy.
Consequently linear, absorbing and central stages retain an actual tree
solution in the original PC candidate. No global solution of that
candidate and no obstruction-freedom of intermediate linear classes is
assumed.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem pc_tree_solution_through_nonPC_history (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (H : ClosedDomains (X := X) w) (hH : HasReductionType P .pc (S.stages 0) H)
    (hneH : (P.withDomains H.domains).NonemptyDomains)
    (honeH : (P.withDomains H.domains).IsOneConsistent)
    (hkinds : ∀ i,S.kinds i≠.pc)
    {x : X} (T : PropagationTree P x) (hx : x∈P.vars) (j : Fin (S.length+1)) :
    ∃ φ : T.Variables → D,T.IsSolution (S.stages j).domains φ ∧
      ∀ v,φ v∈H.domains (T.parent v) := by
  classical
  letI : Fintype T.Variables := Fintype.ofFinite _
  letI : ∀ v : T.Variables,Fintype (S.coordinateCarrier T.parent v) :=
    fun v => by unfold coordinateCarrier; infer_instance
  let C := S.domainChain hw hr T.parent (T.parent_mem_vars hx)
  let U : ∀ v : T.Variables,Set (S.coordinateCarrier T.parent v) :=
    fun v => {a | a.val∈H.domains (T.parent v)}
  have hU : UniformStructuralFamily .pc
      (fun v => (S.stages 0).operation (T.parent v)) U :=
    fun v => (hH.2 (T.parent v) (T.parent_mem_vars hx v)).2.2
  have hv (v : T.Variables) : IsSpecialWeakNearUnanimity ((S.stages 0).operation (T.parent v)) :=
    restrictedOperation_isSpecialWeakNearUnanimity _ hw
  have hUne : ∃ row∈S.treeRelation T,∀ v,row v∈U v := by
    obtain ⟨a,ha⟩ := hneH x hx
    obtain ⟨φ,hφ,_⟩ := T.exists_assignment_at honeH T.rootVariable a
      (by simpa only [T.parent_rootVariable] using ha)
    have hφ0 : T.IsSolution (S.stages 0).domains φ :=
      hφ.change_domains (fun v => hH.1 (T.parent v) (hφ.respects_domains v))
    exact ⟨S.liftTreeSolution T 0 φ hφ0,S.liftTreeSolution_mem T 0 φ hφ0,hφ.respects_domains⟩
  obtain ⟨row,hrow,hs,hu⟩ := pc_relation_feasible_through_nonPC_history
    (fun v => (S.stages 0).operation (T.parent v)) hv hr C
    (S.treeRelation_closed htables T) (S.treeRelation_nonempty_at_stage T hx)
    (S.treeRelation_subdirect_at_stage T) U hU hUne hkinds j
  exact ⟨fun v => (row v).val,(S.treeRelation_stage_iff T j row).mp ⟨hrow,hs⟩,hu⟩

theorem pc_tree_accepts_intersection_through_nonPC_history (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (H : ClosedDomains (X := X) w) (hH : HasReductionType P .pc (S.stages 0) H)
    (hneH : (P.withDomains H.domains).NonemptyDomains)
    (honeH : (P.withDomains H.domains).IsOneConsistent)
    (hkinds : ∀ i,S.kinds i≠.pc)
    {x : X} (T : PropagationTree P x) (hx : x∈P.vars) (j : Fin (S.length+1)) :
    ∃ a,T.Accepts (H.inter (S.stages j)).domains a := by
  obtain ⟨φ,hφ,hh⟩ := S.pc_tree_solution_through_nonPC_history hw hr htables H hH hneH honeH hkinds T hx j
  apply (T.has_solution_iff _).mp
  refine ⟨φ,hφ.change_domains ?_⟩
  intro v
  exact Finset.mem_inter.mpr ⟨hh v,hφ.respects_domains v⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
