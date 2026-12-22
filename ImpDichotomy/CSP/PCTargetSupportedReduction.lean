import ImpDichotomy.CSP.PCTargetTreePersistence
import ImpDichotomy.CSP.PCTargetCoordinatePersistence
import ImpDichotomy.CSP.FiniteLinkedComponentReductions
import ImpDichotomy.CSP.TreePC

/-! # The actual supported final PC reduction in Zhuk 9.4

Actual finite tree propagation is applied to the intersection of the last
strategy domains with the initial PC target. The proved tree persistence
rules out its empty outcome, and the proved coordinate persistence plus
the actual tree projection theorem supplies every PC certificate.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_supported_pc_reduction_to_target (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hkinds : ∀ i, S.kinds i ≠ .pc)
    (top : ClosedDomains (X := Fin n) w)
    (htop : ∀ x ∈ P.vars, IsPCSubuniverse ((S.stages 0).operation x) ((S.stages 0).relative top x))
    (hsubTop : (S.stages 0).subset top)
    (hone : (P.withDomains top.domains).IsOneConsistent)
    (hne : (P.withDomains top.domains).NonemptyDomains)
    (hno : ∀ x ∈ P.vars,
      NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) ∧
      NoProperCenter ((S.stages (Fin.last S.length)).operation x)) :
    ∃ G : ClosedDomains (X := Fin n) w,
      (∀ x, G.domains x ⊆ top.domains x) ∧
      HasReductionType P .pc (S.stages (Fin.last S.length)) G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains := by
  classical
  let A := S.stages (Fin.last S.length)
  let B := top.intersect A
  obtain ⟨F,hFsub,hFone,_⟩ := P.exists_greatest_tree_supported_domains B.domains
  let G : ClosedDomains (X := Fin n) w :=
    ⟨F.domains B.domains,fun x => (F x).values_closed B.closed hconstraints⟩
  have haccepted (x : Fin n) (hx : x ∈ P.vars) : ∃ a, (F x).Accepts B.domains a := by
    obtain ⟨φ,hφ,hφtop⟩ := S.pc_target_tree_feasible hw hr hconstraints hkinds top htop
      hsubTop hone hne (F x) hx
    have hφB : (F x).IsSolution B.domains φ := hφ.change_domains
      (fun v => Finset.mem_inter.mpr ⟨hφtop v,hφ.respects_domains v⟩)
    exact (F x).has_solution_iff B.domains |>.mp ⟨φ,hφB⟩
  have hGne : (P.withDomains G.domains).NonemptyDomains := by
    intro x hx
    obtain ⟨a,ha⟩ := haccepted x hx
    exact ⟨a,(PropagationTree.mem_values _ _ _).mpr ha⟩
  have hBPC : ∀ x ∈ P.vars, IsPCSubuniverse (A.operation x) (A.relative B x) := by
    intro x hx
    have h := (S.pc_target_coordinate_persists hw hr hkinds top hsubTop x hx
      (htop x hx) (hne x hx) (Fin.last S.length)).1
    exact (A.relative_intersect_self top x).symm ▸ h
  have hGtype : HasReductionType P .pc A G := by
    refine ⟨fun x => (hFsub x).trans Finset.inter_subset_right,?_⟩
    intro x hx
    refine ⟨(hno x hx).1,(hno x hx).2,?_⟩
    have h := (F x).accepts_isPC_of_nonempty hw A.domains B.domains
      (S.oneConsistent (Fin.last S.length)) A.closed (fun _ => Finset.inter_subset_right)
      hBPC hno hconstraints hx (haccepted x hx)
    have heq : {a : (A.domains x : Set D) | (F x).Accepts B.domains a.val} = A.relative G x := by
      ext a
      exact (PropagationTree.mem_values _ _ _).symm
    exact heq ▸ h
  exact ⟨G,fun x => (hFsub x).trans Finset.inter_subset_left,hGtype,hFone,hGne⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
