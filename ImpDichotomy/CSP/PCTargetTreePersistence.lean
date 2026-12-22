import ImpDichotomy.CSP.StructuralChainIntersections
import ImpDichotomy.CSP.StrategyTreeRelations
import ImpDichotomy.CSP.PCHomFibers

/-! # An initially supported PC target survives non-PC strategy steps on trees

The target is a literal PC subuniverse of the actual tree solution
algebra, obtained from onto coordinate homomorphisms. Its intersection
with every later actual solution stage is nonempty by the checked
different-type chain theorem. All tree witnesses are constructed.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem pc_target_tree_feasible (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hkinds : ∀ i, S.kinds i ≠ .pc)
    (top : ClosedDomains (X := Fin n) w)
    (htop : ∀ x ∈ P.vars, IsPCSubuniverse ((S.stages 0).operation x) ((S.stages 0).relative top x))
    (hsubTop : (S.stages 0).subset top)
    (hone : (P.withDomains top.domains).IsOneConsistent)
    (hne : (P.withDomains top.domains).NonemptyDomains)
    {x : Fin n} (T : PropagationTree P x) (hx : x ∈ P.vars) :
    ∃ φ : T.Variables → D, T.IsSolution (S.stages (Fin.last S.length)).domains φ ∧
      ∀ v, φ v ∈ top.domains (T.parent v) := by
  classical
  letI : Fintype T.Variables := Fintype.ofFinite _
  let v := fun q : T.Variables => (S.stages 0).operation (T.parent q)
  have hv : ∀ q, IsSpecialWeakNearUnanimity (v q) :=
    fun q => restrictedOperation_isSpecialWeakNearUnanimity ((S.stages 0).closed (T.parent q)) hw
  have hR := S.treeRelation_closed hconstraints T
  let wR := restrictedOperation hR
  have hwR : IsSpecialWeakNearUnanimity wR :=
    restrictedOperation_isSpecialWeakNearUnanimity hR (Relations.productOperation_special v hv)
  let f : ∀ q : T.Variables, OperationHom wR (v q) :=
    fun q => ⟨fun row => row.val q, fun _ => rfl⟩
  have hf : ∀ q, Function.Surjective (f q) := by
    intro q a
    obtain ⟨row,hrow,_,hrowq⟩ := S.treeRelation_subdirect_at_stage T 0 q a a.property
    exact ⟨⟨row,hrow⟩,hrowq⟩
  let C : Set (S.treeRelation T) := {row | ∀ q, (row.val q).val ∈ top.domains (T.parent q)}
  have hC : IsPCSubuniverse wR C :=
    pc_hom_family_preimage hwR v f hf (fun q => (S.stages 0).relative top (T.parent q))
      (fun q => htop _ (T.parent_mem_vars hx q))
  have hCne : C.Nonempty := by
    obtain ⟨a,ha⟩ := hne x hx
    obtain ⟨φ,hφ,_⟩ := T.exists_assignment_at hone T.rootVariable a
      (by simpa only [T.parent_rootVariable] using ha)
    have hφ0 : T.IsSolution (S.stages 0).domains φ :=
      hφ.change_domains (fun q => hsubTop _ (hφ.respects_domains q))
    let row : ∀ q, S.coordinateCarrier T.parent q := fun q => ⟨φ q,hφ0.respects_domains q⟩
    exact ⟨⟨row,hφ0⟩,fun q => hφ.respects_domains q⟩
  let chain := (S.domainChain hw hr T.parent (T.parent_mem_vars hx)).partialChain hv hr hR
    Finset.univ (S.treeRelation_nonempty_at_stage T hx) (S.treeRelation_subdirect_at_stage T)
  have hchainNe : ∀ j, (chain.stages j).Nonempty := by
    intro j
    obtain ⟨row,hrow,hrowS⟩ := S.treeRelation_nonempty_at_stage T hx j
    exact ⟨⟨row,hrow⟩,fun q _ => hrowS q⟩
  obtain ⟨row,hrowC,hrowS⟩ := chain.intersection_nonempty_of_different_kinds hwR hr (kind := .pc) hC hCne
    hchainNe hkinds (Fin.last S.length)
  refine ⟨fun q => (row.val q).val, ?_, hrowC⟩
  exact (S.treeRelation_stage_iff T (Fin.last S.length) row.val).mp
    ⟨row.property,fun q => hrowS q (Finset.mem_univ _)⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
