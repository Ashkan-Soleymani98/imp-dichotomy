import ImpDichotomy.Complexity.MaintainedParameterMaps

/-! # The actual full parameter chart has exactly the maintained affine target as image -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (raw : ScopedInstanceMachine.Data (D := D)) (charts : Data)

noncomputable def parameterBlock (q : primePalette w hm) :
    (Fin (lookup (charts,q.val)).2.length → ZMod q.val) →ₗ[ZMod q.val]
      (Fin (columns w hm q.val raw).length → ZMod q.val) where
  toFun v := ∑ j : Fin (lookup (charts,q.val)).2.length,
    v j • LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length ((lookup (charts,q.val)).2.get j)
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp only [Pi.smul_apply,Finset.smul_sum,smul_smul,RingHom.id_apply,smul_eq_mul]

theorem parameterBlock_single (q : primePalette w hm) (j : Fin (lookup (charts,q.val)).2.length) (c : ZMod q.val) :
    parameterBlock w hm raw charts q (Pi.single j c)=
      c • LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length ((lookup (charts,q.val)).2.get j) := by
  classical
  simp only [parameterBlock,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,ite_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem parameterBlock_mem_span (q : primePalette w hm)
    (v : Fin (lookup (charts,q.val)).2.length → ZMod q.val) :
    parameterBlock w hm raw charts q v∈Submodule.span (ZMod q.val) (directionSet w hm raw charts q) := by
  change (∑ j : Fin (lookup (charts,q.val)).2.length,
    v j • LinearSolutionImage.wordVector q.val (columns w hm q.val raw).length ((lookup (charts,q.val)).2.get j))∈_
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨_,List.get_mem _ j,rfl⟩

theorem span_le_parameterBlock_range (q : primePalette w hm) :
    Submodule.span (ZMod q.val) (directionSet w hm raw charts q) ≤
      LinearMap.range (parameterBlock w hm raw charts q) := by
  apply Submodule.span_le.mpr
  rintro v ⟨word,hw,rfl⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hw
  refine ⟨Pi.single j 1,?_⟩
  rw [parameterBlock_single,hj,one_smul]

theorem parameterChart_mem_target (v : Parameters w hm charts) :
    parameterChart w hm raw charts v∈affineTarget w hm raw charts := by
  intro q
  change anchor w hm raw charts q+parameterBlock w hm raw charts q (v q)-anchor w hm raw charts q∈_
  rw [add_sub_cancel_left]
  exact parameterBlock_mem_span w hm raw charts q (v q)

theorem exists_parameterChart_of_mem_target (z : LinearSolutionImage.Space w hm raw)
    (hz : z∈affineTarget w hm raw charts) : ∃ v : Parameters w hm charts,parameterChart w hm raw charts v=z := by
  classical
  have hex (q : primePalette w hm) : ∃ v,parameterBlock w hm raw charts q v=z q-anchor w hm raw charts q :=
    span_le_parameterBlock_range w hm raw charts q (hz q)
  choose v hv using hex
  refine ⟨v,?_⟩
  funext q
  change anchor w hm raw charts q+parameterBlock w hm raw charts q (v q)=z q
  rw [hv q]
  abel

theorem parameterChart_range : Set.range (parameterChart w hm raw charts)=affineTarget w hm raw charts := by
  ext z
  exact ⟨fun ⟨v,hv⟩ => hv ▸ parameterChart_mem_target w hm raw charts v,
    exists_parameterChart_of_mem_target w hm raw charts z⟩

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
