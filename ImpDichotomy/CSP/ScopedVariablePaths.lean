import ImpDichotomy.CSP.ScopedConstraintLinks

/-!
# Structural paths in nonfragmented scoped instances

An occurring root is joined to every occurring variable by an actual coded
constraint path when the instance is not fragmented. Unused variables are
deliberately excluded from this structural statement, as in Zhuk's definition
of fragmentation; later solution extension handles them separately.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {n : ℕ} {D : Type} [DecidableEq D]

theorem exists_variable_path_of_not_fragmented (P : ScopedInstance (Fin n) D)
    (hnot : ¬ P.IsFragmented) (root y : P.vars) (hroot : P.Occurs root.val) (hy : P.Occurs y.val) :
    Nonempty (ConstraintPath P.codedInstance root y) := by
  classical
  by_contra hpath
  let A : Finset (Fin n) := P.vars.filter (fun x =>
    ∃ hx : x ∈ P.vars, Nonempty (ConstraintPath P.codedInstance root ⟨x, hx⟩))
  have hrootA : root.val ∈ A :=
    Finset.mem_filter.mpr ⟨root.property, root.property, ⟨.nil root⟩⟩
  have hyA : y.val ∉ A := by
    intro h
    obtain ⟨hy', hpy⟩ := (Finset.mem_filter.mp h).2
    exact hpath hpy
  apply hnot
  refine ⟨A, Finset.filter_subset _ _, ⟨root.val, hrootA, hroot⟩,
    ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, hyA⟩, hy⟩, ?_⟩
  intro c hc
  by_cases hsome : ∃ x : c.scope, x.val ∈ A
  · left
    obtain ⟨x, hxA⟩ := hsome
    obtain ⟨hx, ⟨path⟩⟩ := (Finset.mem_filter.mp hxA).2
    intro z hz
    let zv : c.scope := ⟨z, hz⟩
    obtain ⟨link, hlink⟩ := P.exists_codedScopeLink c hc x zv
    apply Finset.mem_filter.mpr
    refine ⟨P.scopes_subset c hc hz, P.scopes_subset c hc hz, ?_⟩
    exact ⟨path.append (.cons link (.nil _))⟩
  · right
    intro z hz
    apply Finset.mem_sdiff.mpr
    refine ⟨P.scopes_subset c hc hz, ?_⟩
    intro hzA
    exact hsome ⟨⟨z, hz⟩, hzA⟩

end ImpDichotomy.CSP.ScopedInstance
