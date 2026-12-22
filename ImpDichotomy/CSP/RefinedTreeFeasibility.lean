import ImpDichotomy.CSP.RepeatedTreePropagation
import ImpDichotomy.CSP.CentralPCHelly

/-!
# Tree feasibility after one-coordinate refinement of a supported reduction

Same-parent pairs follow from actual strategy propagation. Different-parent
pairs are filled in the existing one-consistent reduction, retaining the
single refined coordinate. This is the feasibility step needed for the
central/PC minimality argument of Zhuk Theorem 9.3.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem refined_coordinate_tree_feasible (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (G : ClosedDomains (X := Fin n) w)
    (hGA : (S.stages (Fin.last S.length)).subset G)
    (hGs : (P.withDomains G.domains).IsOneConsistent)
    {kind : ReductionKind} (B : ClosedDomains (X := Fin n) w)
    (hB : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hBne : ∀ x ∈ P.vars, (B.domains x).Nonempty)
    (hBG : G.subset B)
    (habs : kind ≠ .absorbing) (hlin : kind ≠ .linear)
    (selected : Fin n)
    (hfull : ∀ y, y ≠ selected → B.domains y = G.domains y)
    {x : Fin n} (T : PropagationTree P x) (hx : x ∈ P.vars) :
    ∃ φ : T.Variables → D, T.IsSolution (S.stages (Fin.last S.length)).domains φ ∧
      ∀ i, φ i ∈ B.domains (T.parent i) := by
  classical
  letI : Fintype T.Variables := Fintype.ofFinite _
  let A := S.stages (Fin.last S.length)
  let R : Set (T.Variables → D) := {φ | T.IsSolution A.domains φ}
  have hR : IsSubuniverse (powerOperation w) R := T.solution_relation_closed A.closed hconstraints
  have hRne : R.Nonempty := by
    obtain ⟨a, ha⟩ := S.nonempty (Fin.last S.length) x hx
    obtain ⟨φ, hφ, _⟩ := T.exists_assignment_at (S.oneConsistent (Fin.last S.length)) T.rootVariable a
      (by simpa only [T.parent_rootVariable] using ha)
    exact ⟨φ, hφ⟩
  letI : Nonempty R := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
  letI : Fintype R := Fintype.ofFinite _
  have hwR := restrictedOperation_isSpecialWeakNearUnanimity hR (powerOperation_isSpecialWeakNearUnanimity hw)
  let f : ∀ i : T.Variables, OperationHom (restrictedOperation hR) (A.operation (T.parent i)) :=
    fun i => { toFun := fun φ => ⟨φ.val i, φ.property.respects_domains i⟩
               map_operation := fun _ => Subtype.ext rfl }
  have hf : ∀ i : T.Variables, Function.Surjective (f i) := by
    intro i a
    obtain ⟨φ, hφ, hφi⟩ := T.exists_assignment_at (S.oneConsistent (Fin.last S.length)) i a.val a.property
    exact ⟨⟨φ, hφ⟩, Subtype.ext hφi⟩
  let C : T.Variables → Set R := fun i => {φ | φ.val i ∈ B.domains (T.parent i)}
  have htypes (i : T.Variables) : HasStructuralType kind (restrictedOperation hR) (C i) := by
    have htarget := (hB.coordinate_family T.parent (T.parent_mem_vars hx)).coordinate i
    exact htarget.preimage_of_surjective (f i) (hf i) hwR hr
  have hpairs (i j : T.Variables) : (C i ∩ C j).Nonempty := by
    by_cases hij : T.parent i = T.parent j
    · obtain ⟨φ, hφ, hi, hj⟩ := S.tree_same_parent_intersection hw hr hconstraints hcycle B hB hBne
        hlin T hx i j hij
      exact ⟨⟨φ, hφ⟩, hi, hj⟩
    · by_cases hi : T.parent i = selected
      · have hj : T.parent j ≠ selected := fun hj => hij (hi.trans hj.symm)
        obtain ⟨a, ha⟩ := hBne (T.parent i) (T.parent_mem_vars hx i)
        obtain ⟨φ, hφ, hφi⟩ := T.exists_assignment_at hGs i a (hBG _ ha)
        have hφA : T.IsSolution A.domains φ :=
          hφ.change_domains (fun q => hGA _ (hφ.respects_domains q))
        refine ⟨⟨φ, hφA⟩, ?_, ?_⟩
        · change φ i ∈ B.domains (T.parent i)
          exact hφi.symm ▸ ha
        · change φ j ∈ B.domains (T.parent j)
          rw [hfull _ hj]
          exact hφ.respects_domains j
      · obtain ⟨a, ha⟩ := hBne (T.parent j) (T.parent_mem_vars hx j)
        obtain ⟨φ, hφ, hφj⟩ := T.exists_assignment_at hGs j a (hBG _ ha)
        have hφA : T.IsSolution A.domains φ :=
          hφ.change_domains (fun q => hGA _ (hφ.respects_domains q))
        refine ⟨⟨φ, hφA⟩, ?_, ?_⟩
        · change φ i ∈ B.domains (T.parent i)
          rw [hfull _ hi]
          exact hφ.respects_domains i
        · change φ j ∈ B.domains (T.parent j)
          exact hφj.symm ▸ ha
  obtain ⟨φ, hφC⟩ := central_pc_family_nonempty_of_pairwise hwR hr habs hlin C htypes hpairs
  exact ⟨φ.val, φ.property, hφC⟩

theorem refined_coordinate_tree_accepted (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (G : ClosedDomains (X := Fin n) w)
    (hGA : (S.stages (Fin.last S.length)).subset G)
    (hGs : (P.withDomains G.domains).IsOneConsistent)
    {kind : ReductionKind} (B : ClosedDomains (X := Fin n) w)
    (hB : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hBne : ∀ x ∈ P.vars, (B.domains x).Nonempty)
    (hBG : G.subset B)
    (habs : kind ≠ .absorbing) (hlin : kind ≠ .linear)
    (selected : Fin n)
    (hfull : ∀ y, y ≠ selected → B.domains y = G.domains y)
    {x : Fin n} (T : PropagationTree P x) (hx : x ∈ P.vars) :
    ∃ a, T.Accepts B.domains a := by
  obtain ⟨φ, hφ, hφB⟩ := S.refined_coordinate_tree_feasible hw hr hconstraints hcycle G hGA hGs B hB hBne hBG habs hlin
    selected hfull T hx
  exact T.has_solution_iff B.domains |>.mp ⟨φ, hφ.change_domains hφB⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
