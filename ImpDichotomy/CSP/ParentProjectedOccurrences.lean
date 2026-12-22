import ImpDichotomy.CSP.ParentProjectedInstance

/-! # Actual occurrence witnesses on both sides of the parent projection -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem parentProjectedInstance_occurs_parent
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    {x : X} (hx : (P.parentProjectedInstance U A parent hparent).Occurs x) :
    ∃ y, U.Occurs y ∧ parent y = x := by
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hpair := (P.mem_parentProjectionPairs U A parent hparent q).mp (Finset.mem_toList.mp hq)
  rw [P.original_parent_projection_scope U A parent hparent q.1 q.2 hpair.2] at hxc
  obtain ⟨y, hy, hparenty⟩ := Finset.mem_image.mp hxc
  exact ⟨y, ⟨_, List.get_mem _ q.1, hy⟩, hparenty⟩

theorem parentProjectedInstance_occurs_of_pair
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (q : Fin U.constraints.length × Fin P.constraints.length)
    (hq : q ∈ P.parentProjectionPairs U A parent hparent)
    {y : Y} (hy : y ∈ (U.constraints.get q.1).scope) :
    (P.parentProjectedInstance U A parent hparent).Occurs (parent y) := by
  have hpair := (P.mem_parentProjectionPairs U A parent hparent q).mp hq
  refine ⟨_, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩, ?_⟩
  rw [P.original_parent_projection_scope U A parent hparent q.1 q.2 hpair.2]
  exact Finset.mem_image.mpr ⟨y, hy, rfl⟩

end ImpDichotomy.CSP.ScopedInstance
