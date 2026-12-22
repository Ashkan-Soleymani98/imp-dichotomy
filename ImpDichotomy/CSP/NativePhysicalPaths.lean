import ImpDichotomy.CSP.NativeScopedSystems

/-! # Actual native path skeletons for the physical scoped table projections -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {A : X → Finset D} {m : ℕ}

theorem System.exists_path_for_physical_projection (P : System X (fun x => (A x : Set D)) m)
    (j : Fin m) (x y : (P.constraint j).toScoped.scope) :
    ∃ path : ConstraintPath P x.val y.val,
      ∀ a : (A x.val : Set D), ∀ b : (A y.val : Set D), path.Supports a b →
        (a.val, b.val) ∈ (P.constraint j).toScoped.binaryProjection A x y := by
  let i := (P.constraint j).physicalArgument x
  let i' := (P.constraint j).physicalArgument y
  have hi := (P.constraint j).physicalArgument_scope x
  have hi' := (P.constraint j).physicalArgument_scope y
  refine ⟨(ConstraintPath.transport hi.symm).append
    ((ConstraintPath.step j i i').append (.transport hi')), ?_⟩
  intro a b hab
  obtain ⟨a₀, ha₀, b₀, ⟨t, ht, hcoh, hti, hti'⟩, hb₀⟩ := hab
  let row := (P.constraint j).physicalRow t
  have hrow := (P.constraint j).physicalRow_mem_toScoped ht hcoh
  apply (ScopedConstraint.mem_binaryProjection _ A x y a.val b.val).mpr
  refine ⟨row, hrow, (P.constraint j).toScoped_table_admissible hrow, ?_, ?_⟩
  · change (t i).val = a.val
    rw [hti, ← ha₀]
    exact castValue_subtype_val hi.symm a
  · change (t i').val = b.val
    rw [hti']
    have h := congrArg Subtype.val hb₀
    simpa only [castValue_subtype_val] using h

end ImpDichotomy.CSP.Heterogeneous
