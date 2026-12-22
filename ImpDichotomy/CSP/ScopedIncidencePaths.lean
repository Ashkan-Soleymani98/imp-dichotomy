import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.Irreducibility

/-!
# Actual incidence paths in nonfragmented scoped instances

A failed connection partitions the actual finite variable set into one
incidence component and its complement. Every constraint lies wholly on
one side. Thus nonfragmentation constructs a literal native constraint
path between any two occurring variables, including repeated constraints
and empty scopes without treating unused variables as a component.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}

def VariableStep (P : ScopedInstance X D) (x y : X) : Prop :=
  ∃ c ∈ P.constraints, x ∈ c.scope ∧ y ∈ c.scope

def VariableConnected (P : ScopedInstance X D) : X → X → Prop := Relation.ReflTransGen P.VariableStep

theorem fragmented_of_variable_not_connected (P : ScopedInstance X D) {x y : X}
    (hx : P.Occurs x) (hy : P.Occurs y) (hnot : ¬P.VariableConnected x y) : P.IsFragmented := by
  classical
  have hxP : x ∈ P.vars := by obtain ⟨c, hc, hxc⟩ := hx; exact P.scopes_subset c hc hxc
  have hyP : y ∈ P.vars := by obtain ⟨c, hc, hyc⟩ := hy; exact P.scopes_subset c hc hyc
  let region := P.vars.filter (fun z => P.VariableConnected x z)
  refine ⟨region, Finset.filter_subset _ _, ⟨x, Finset.mem_filter.mpr ⟨hxP, .refl⟩, hx⟩,
    ⟨y, Finset.mem_sdiff.mpr ⟨hyP, ?_⟩, hy⟩, ?_⟩
  · intro h
    exact hnot (Finset.mem_filter.mp h).2
  · intro c hc
    by_cases hhit : ∃ z ∈ c.scope, P.VariableConnected x z
    · obtain ⟨z, hzc, hxz⟩ := hhit
      left
      intro q hqc
      exact Finset.mem_filter.mpr ⟨P.scopes_subset c hc hqc,
        hxz.tail ⟨c, hc, hzc, hqc⟩⟩
    · right
      intro q hqc
      exact Finset.mem_sdiff.mpr ⟨P.scopes_subset c hc hqc,
        fun hq => hhit ⟨q, hqc, (Finset.mem_filter.mp hq).2⟩⟩

theorem variableConnected_of_not_fragmented (P : ScopedInstance X D)
    (hnf : ¬P.IsFragmented) {x y : X} (hx : P.Occurs x) (hy : P.Occurs y) :
    P.VariableConnected x y := by
  by_contra hnot
  exact hnf (P.fragmented_of_variable_not_connected hx hy hnot)

theorem variableConnected_native_path (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    {x y : X} (hx : x ∈ P.vars) (hy : y ∈ P.vars) (h : P.VariableConnected x y) :
    Nonempty (Heterogeneous.ConstraintPath (P.domainSystem A) ⟨x, hx⟩ ⟨y, hy⟩) := by
  induction h with
  | refl => exact ⟨.nil _⟩
  | @tail z z' hxz hzz' ih =>
      obtain ⟨c, hc, hzc, hz'c⟩ := hzz'
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
      have hzP := P.scopes_subset _ (List.get_mem _ j) hzc
      obtain ⟨path⟩ := ih hzP
      exact ⟨path.append (Heterogeneous.ConstraintPath.step (P := P.domainSystem A) j
        ⟨z, hzc⟩ ⟨z', hz'c⟩)⟩

theorem native_path_of_not_fragmented (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (hnf : ¬P.IsFragmented) {x y : P.vars} (hx : P.Occurs x.val) (hy : P.Occurs y.val) :
    Nonempty (Heterogeneous.ConstraintPath (P.domainSystem A) x y) :=
  P.variableConnected_native_path A x.property y.property (P.variableConnected_of_not_fragmented hnf hx hy)

end ImpDichotomy.CSP.ScopedInstance
