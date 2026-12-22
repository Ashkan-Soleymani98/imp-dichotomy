import ImpDichotomy.CSP.StrategyDomainChains
import ImpDichotomy.CSP.TreeAbsorption

/-!
# Actual heterogeneous tree relations along a reduction strategy

The coordinate carrier is the actual initial domain of the copied
variable's parent. The relation is the complete solution set of the
actual propagation tree. Every stage is compatible, nonempty and
subdirect by the strategy's checked one-consistency and nonempty domains.
These proofs discharge the semantic premises of structural strategy
propagation for tree formulas.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D}
    {P : ScopedInstance X D}

def treeRelation (S : ReductionStrategy P w) {x : X} (T : PropagationTree P x) :
    Set (∀ v : T.Variables, S.coordinateCarrier T.parent v) :=
  {row | T.IsSolution (S.stages 0).domains (fun v => (row v).val)}

def liftTreeSolution (S : ReductionStrategy P w) {x : X} (T : PropagationTree P x)
    (j : Fin (S.length + 1)) (φ : T.Variables → D)
    (hφ : T.IsSolution (S.stages j).domains φ) :
    ∀ v : T.Variables, S.coordinateCarrier T.parent v := fun v =>
  ⟨φ v, by
    rw [S.initial]
    exact S.stage_subset_original j _ (hφ.respects_domains v)⟩

omit [Fintype D] in
theorem liftTreeSolution_mem (S : ReductionStrategy P w) {x : X} (T : PropagationTree P x)
    (j : Fin (S.length + 1)) (φ : T.Variables → D)
    (hφ : T.IsSolution (S.stages j).domains φ) : S.liftTreeSolution T j φ hφ ∈ S.treeRelation T := by
  apply hφ.change_domains
  exact fun v => (S.liftTreeSolution T j φ hφ v).property

omit [Fintype D] in
theorem liftTreeSolution_stage (S : ReductionStrategy P w) {x : X} (T : PropagationTree P x)
    (j : Fin (S.length + 1)) (φ : T.Variables → D)
    (hφ : T.IsSolution (S.stages j).domains φ) :
    ∀ v, S.liftTreeSolution T j φ hφ v ∈ S.coordinateDomains T.parent j v :=
  fun v => hφ.respects_domains v

omit [Fintype D] in
theorem treeRelation_stage_iff (S : ReductionStrategy P w) {x : X} (T : PropagationTree P x)
    (j : Fin (S.length + 1)) (row : ∀ v : T.Variables, S.coordinateCarrier T.parent v) :
    (row ∈ S.treeRelation T ∧ ∀ v, row v ∈ S.coordinateDomains T.parent j v) ↔
      T.IsSolution (S.stages j).domains (fun v => (row v).val) := by
  constructor
  · rintro ⟨hrow, hstage⟩
    exact hrow.change_domains hstage
  · intro hrow
    exact ⟨hrow.change_domains (fun v => (row v).property), hrow.respects_domains⟩

omit [Fintype D] in
theorem treeRelation_closed (S : ReductionStrategy P w)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {x : X} (T : PropagationTree P x) :
    IsSubuniverse (Relations.productOperation (fun v => (S.stages 0).operation (T.parent v)))
      (S.treeRelation T) := by
  intro rows hrows
  exact T.solution_relation_closed (S.stages 0).closed hconstraints
    (fun q v => (rows q v).val) hrows

omit [Fintype D] in
theorem treeRelation_nonempty_at_stage (S : ReductionStrategy P w) {x : X}
    (T : PropagationTree P x) (hx : x ∈ P.vars) (j : Fin (S.length + 1)) :
    ∃ row ∈ S.treeRelation T, ∀ v, row v ∈ S.coordinateDomains T.parent j v := by
  classical
  obtain ⟨a, ha⟩ := S.nonempty j x hx
  obtain ⟨φ, hφ, _⟩ := T.exists_assignment_at (S.oneConsistent j) T.rootVariable a
    (by simpa only [T.parent_rootVariable] using ha)
  exact ⟨S.liftTreeSolution T j φ hφ, S.liftTreeSolution_mem T j φ hφ,
    S.liftTreeSolution_stage T j φ hφ⟩

omit [Fintype D] in
theorem treeRelation_subdirect_at_stage (S : ReductionStrategy P w) {x : X}
    (T : PropagationTree P x) (j : Fin (S.length + 1)) (v : T.Variables)
    (a : S.coordinateCarrier T.parent v) (ha : a ∈ S.coordinateDomains T.parent j v) :
    ∃ row ∈ S.treeRelation T,
      (∀ q, row q ∈ S.coordinateDomains T.parent j q) ∧ row v = a := by
  classical
  obtain ⟨φ, hφ, hφv⟩ := T.exists_assignment_at (S.oneConsistent j) v a.val ha
  exact ⟨S.liftTreeSolution T j φ hφ, S.liftTreeSolution_mem T j φ hφ,
    S.liftTreeSolution_stage T j φ hφ, Subtype.ext hφv⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
