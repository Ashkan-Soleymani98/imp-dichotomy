import ImpDichotomy.CSP.StrategyTreeRelations
import ImpDichotomy.CSP.StructuralFamilyPullbacks

/-!
# Actual one-step strategy propagation for tree projections

The relation-theoretic theorem is applied to the actual heterogeneous
tree solution relation, using the checked domain-chain adapter. Its
nonempty and subdirect stage premises are proved from one-consistency.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] {r n : ℕ}

theorem structural_strategy_propagation_positive
    (v : ∀ i, (Fin r → A i) → A i) (hv : ∀ i, IsSpecialWeakNearUnanimity (v i))
    (hr : 2 ≤ r) (S : StructuralDomainChain v n) (hn : 0 < n)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation v) R)
    (free : Finset I)
    (hne : ∀ j, ∃ row ∈ R, ∀ q, row q ∈ S.domains j q)
    (hsub : ∀ j i, ∀ a ∈ S.domains j i,
      ∃ row ∈ R, (∀ q, row q ∈ S.domains j q) ∧ row i = a)
    {kind : ReductionKind} (U : ∀ i, Set (A i))
    (hU : UniformStructuralFamily kind
      (fun i => restrictedOperation (S.closed (Fin.last n) i))
      (fun i => {a : S.domains (Fin.last n) i | a.val ∈ U i}))
    (hnonlinear : kind ≠ .linear ∨ S.kinds ⟨0, hn⟩ ≠ .linear)
    (hUne : ∀ i, (U i).Nonempty) (hUsub : ∀ i, U i ⊆ S.domains (Fin.last n) i)
    (hprojection : ∃ row ∈ R, ∀ i ∈ free, row i ∈ U i) :
    ∃ row ∈ R, (∀ q, row q ∈ S.domains ⟨1, by omega⟩ q) ∧
      ∀ i ∈ free, row i ∈ U i := by
  cases n with
  | zero => omega
  | succ n =>
      exact structural_strategy_propagation v hv hr S hR free hne hsub U hU
        hnonlinear hUne hUsub hprojection

end ImpDichotomy.CSP.AlgebraicReductions

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem tree_projection_first_step (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (hn : 0 < S.length)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {kind : ReductionKind} (B : ClosedDomains (X := X) w)
    (hB : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hBne : ∀ x ∈ P.vars, (B.domains x).Nonempty)
    (hnonlinear : kind ≠ .linear ∨ S.kinds ⟨0, hn⟩ ≠ .linear)
    {x : X} (T : PropagationTree P x) (hx : x ∈ P.vars) (free : Finset T.Variables)
    (hprojection : ∃ φ : T.Variables → D,
      T.IsSolution (S.stages 0).domains φ ∧ ∀ i ∈ free, φ i ∈ B.domains (T.parent i)) :
    ∃ φ : T.Variables → D, T.IsSolution (S.stages ⟨1, by omega⟩).domains φ ∧
      ∀ i ∈ free, φ i ∈ B.domains (T.parent i) := by
  classical
  letI : Fintype T.Variables := Fintype.ofFinite _
  letI : ∀ i : T.Variables, Fintype (S.coordinateCarrier T.parent i) :=
    fun i => by unfold coordinateCarrier; infer_instance
  have hparent := T.parent_mem_vars hx
  let C := S.domainChain hw hr T.parent hparent
  let U : ∀ i : T.Variables, Set (S.coordinateCarrier T.parent i) :=
    fun i => {a | a.val ∈ B.domains (T.parent i)}
  have hv (i : T.Variables) : IsSpecialWeakNearUnanimity ((S.stages 0).operation (T.parent i)) :=
    restrictedOperation_isSpecialWeakNearUnanimity _ hw
  have hwlast (i : T.Variables) :
      IsSpecialWeakNearUnanimity (restrictedOperation (S.coordinateDomains_closed T.parent
        (Fin.last S.length) i)) := restrictedOperation_isSpecialWeakNearUnanimity _ (hv i)
  have hfamily := hB.coordinate_family T.parent hparent
  have hU : UniformStructuralFamily kind
      (fun i => restrictedOperation (C.closed (Fin.last S.length) i))
      (fun i => {a : C.domains (Fin.last S.length) i | a.val ∈ U i}) :=
    hfamily.pullback _ _ hwlast hr (S.coordinateStageHom T.parent (Fin.last S.length))
      (S.coordinateStageHom_surjective T.parent (Fin.last S.length)) _
  have hUne (i : T.Variables) : (U i).Nonempty := by
    obtain ⟨a, ha⟩ := hBne _ (hparent i)
    have ha0 : a ∈ (S.stages 0).domains (T.parent i) := by
      rw [S.initial]
      exact S.stage_subset_original (Fin.last S.length) _ (hB.1 _ ha)
    exact ⟨⟨a, ha0⟩, ha⟩
  have hUsub : ∀ i, U i ⊆ C.domains (Fin.last S.length) i := fun i _ ha => hB.1 _ ha
  have hprojection' : ∃ row ∈ S.treeRelation T, ∀ i ∈ free, row i ∈ U i := by
    obtain ⟨φ, hφ, hφB⟩ := hprojection
    exact ⟨S.liftTreeSolution T 0 φ hφ, S.liftTreeSolution_mem T 0 φ hφ, hφB⟩
  obtain ⟨row, hrow, hrowStage, hrowB⟩ := structural_strategy_propagation_positive
    (fun i => (S.stages 0).operation (T.parent i)) hv hr C hn
    (S.treeRelation_closed hconstraints T) free (S.treeRelation_nonempty_at_stage T hx)
    (S.treeRelation_subdirect_at_stage T) U hU hnonlinear hUne hUsub hprojection'
  exact ⟨fun i => (row i).val, (S.treeRelation_stage_iff T _ row).mp ⟨hrow, hrowStage⟩, hrowB⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
