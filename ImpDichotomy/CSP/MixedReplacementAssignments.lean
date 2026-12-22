import ImpDichotomy.CSP.ParallelogramMixedProjections

/-! # Actual assignment lifts from the replacement to all mixed names

Shared free names retain their actual replacement values. Only old
internal names use separately supplied current-domain values.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

variable {X D : Type} [DecidableEq X]

def assignmentLift (free : Finset X) (old : X → D) (fresh : Variable free → D) :
    MixedVariable free → D
  | .inl x => if hx : x∈free then fresh (.inl ⟨x,hx⟩) else old x
  | .inr z => fresh (.inr z)

theorem assignmentLift_embedding (free : Finset X) (old : X → D) (fresh : Variable free → D)
    (z : Variable free) : assignmentLift free old fresh (replacementEmbedding free z)=fresh z := by
  rcases z with x | z
  · simp only [replacementEmbedding,assignmentLift,dif_pos x.property]
  · rfl

theorem assignmentLift_respects (free : Finset X) (E : MixedVariable free → Finset D)
    (old : X → D) (fresh : Variable free → D)
    (hold : ∀ x,old x∈E (.inl x))
    (hfresh : ∀ z,fresh z∈E (replacementEmbedding free z)) :
    ∀ y,assignmentLift free old fresh y∈E y := by
  intro y
  rcases y with x | z
  · by_cases hx : x∈free
    · simpa only [assignmentLift,dif_pos hx] using hfresh (.inl ⟨x,hx⟩)
    · simpa only [assignmentLift,dif_neg hx] using hold x
  · exact hfresh (.inr z)

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
