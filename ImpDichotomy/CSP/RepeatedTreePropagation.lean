import ImpDichotomy.CSP.StrategyTreePropagation
import ImpDichotomy.CSP.StrategySuffixFinal
import ImpDichotomy.CSP.TreeRetargeting
import ImpDichotomy.CSP.TreePairPaths

/-!
# Repeated strategy propagation and same-parent tree intersections

Every induction step uses the actual suffix strategy and an explicit
equivalence of the retargeted tree's copied variables. Thus a feasible
nonlinear final-domain projection remains feasible at every strategy
stage. The same-parent corollary supplies the tree intersection argument
in Zhuk Corollary 8.26.1 from actual cycle consistency.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem tree_projection_at_stage (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {kind : ReductionKind} (B : ClosedDomains (X := X) w)
    (hB : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hBne : ∀ x ∈ P.vars, (B.domains x).Nonempty) (hkind : kind ≠ .linear)
    {x : X} (T : PropagationTree P x) (hx : x ∈ P.vars) (free : Finset T.Variables)
    (hprojection : ∃ φ : T.Variables → D,
      T.IsSolution (S.stages 0).domains φ ∧ ∀ i ∈ free, φ i ∈ B.domains (T.parent i))
    (j : Fin (S.length + 1)) :
    ∃ φ : T.Variables → D, T.IsSolution (S.stages j).domains φ ∧
      ∀ i ∈ free, φ i ∈ B.domains (T.parent i) := by
  classical
  induction j using Fin.induction with
  | zero => exact hprojection
  | succ j ih =>
      obtain ⟨φ, hφ, hφB⟩ := ih
      have hk : j.val ≤ S.length := Nat.le_of_lt j.isLt
      let Q := P.withDomains (S.stages ⟨j.val, by omega⟩).domains
      let R := S.suffix j.val hk
      let T' := T.retargetDomains (S.stages ⟨j.val, by omega⟩).domains
      let e := T.retargetEquiv (S.stages ⟨j.val, by omega⟩).domains
      let free' := free.map e.toEmbedding
      have hpositive : 0 < R.length := by
        change 0 < S.length - j.val
        have := j.isLt
        omega
      have hB' : HasReductionType Q kind (R.stages (Fin.last R.length)) B := by
        change HasReductionType P kind ((S.suffix j.val hk).stages
          (Fin.last (S.suffix j.val hk).length)) B
        rw [S.suffix_final]
        exact hB
      have hprojection' : ∃ ψ : T'.Variables → D, T'.IsSolution (R.stages 0).domains ψ ∧
          ∀ i ∈ free', ψ i ∈ B.domains (T'.parent i) := by
        refine ⟨fun v => φ (e.symm v), ?_, ?_⟩
        · exact (T.retarget_solution_iff _ _ φ).mp hφ
        · intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
          change φ (e.symm (e u)) ∈ B.domains (T'.parent (e u))
          simpa only [e, T', Equiv.symm_apply_apply, T.retargetEquiv_parent] using hφB u hu
      obtain ⟨ψ, hψ, hψB⟩ := R.tree_projection_first_step hw hr hpositive hconstraints
        B hB' hBne (Or.inl hkind) T' hx free' hprojection'
      let θ : T.Variables → D := fun v => ψ (e v)
      have hθ : T.IsSolution (S.stages j.succ).domains θ := by
        apply (T.retarget_solution_iff (S.stages ⟨j.val, by omega⟩).domains
          (S.stages j.succ).domains θ).mpr
        have hψ' : T'.IsSolution (S.stages j.succ).domains ψ := hψ
        simpa only [θ, e, T', Equiv.apply_symm_apply] using hψ'
      refine ⟨θ, hθ, ?_⟩
      intro u hu
      have hmem : e u ∈ free' := Finset.mem_map.mpr ⟨u, hu, rfl⟩
      change ψ (e u) ∈ B.domains (T.parent u)
      simpa only [e, T', T.retargetEquiv_parent] using hψB (e u) hmem

theorem tree_projection_final (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {kind : ReductionKind} (B : ClosedDomains (X := X) w)
    (hB : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hBne : ∀ x ∈ P.vars, (B.domains x).Nonempty) (hkind : kind ≠ .linear)
    {x : X} (T : PropagationTree P x) (hx : x ∈ P.vars) (free : Finset T.Variables)
    (hprojection : ∃ φ : T.Variables → D,
      T.IsSolution (S.stages 0).domains φ ∧ ∀ i ∈ free, φ i ∈ B.domains (T.parent i)) :
    ∃ φ : T.Variables → D, T.IsSolution (S.stages (Fin.last S.length)).domains φ ∧
      ∀ i ∈ free, φ i ∈ B.domains (T.parent i) :=
  S.tree_projection_at_stage hw hr hconstraints B hB hBne hkind T hx free hprojection (Fin.last S.length)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem tree_same_parent_intersection (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    {kind : ReductionKind} (B : ClosedDomains (X := Fin n) w)
    (hB : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hBne : ∀ x ∈ P.vars, (B.domains x).Nonempty) (hkind : kind ≠ .linear)
    {x : Fin n} (T : PropagationTree P x) (hx : x ∈ P.vars)
    (u v : T.Variables) (hparent : T.parent u = T.parent v) :
    ∃ φ : T.Variables → D, T.IsSolution (S.stages (Fin.last S.length)).domains φ ∧
      φ u ∈ B.domains (T.parent u) ∧ φ v ∈ B.domains (T.parent v) := by
  classical
  obtain ⟨a, haB⟩ := hBne (T.parent u) (T.parent_mem_vars hx u)
  have ha : a ∈ P.domains (T.parent u) :=
    S.stage_subset_original (Fin.last S.length) _ (hB.1 _ haB)
  obtain ⟨φ, hφ, hφu, hφv⟩ := T.exists_assignment_equal_parents hcycle hx u v hparent a ha
  have hprojection : ∃ φ : T.Variables → D, T.IsSolution (S.stages 0).domains φ ∧
      ∀ i ∈ ({u, v} : Finset T.Variables), φ i ∈ B.domains (T.parent i) := by
    refine ⟨φ, ?_, ?_⟩
    · simpa only [S.initial] using hφ
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hφu.symm ▸ haB
      · have heq : i = v := Finset.mem_singleton.mp hi
        subst i
        rw [hφv, ← hparent]
        exact haB
  obtain ⟨ψ, hψ, hψB⟩ := S.tree_projection_final hw hr hconstraints B hB hBne hkind
    T hx {u, v} hprojection
  exact ⟨ψ, hψ, hψB u (by simp), hψB v (by simp)⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
