import ImpDichotomy.CSP.NativeParallelogramMixedSystems
import ImpDichotomy.CSP.ParentBridgeTransport

/-! # Exact semantics of the surrounding three-copy system -/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Relations

variable {X : Type} {A : X → Type} {m l : ℕ} [DecidableEq X]

theorem replacementRead_embedding (free : Finset X) (a : ∀ y,A (mixedParent free y))
    (z : Variable free) :
    castValue (mixedParent_embedding free z) (a (replacementEmbedding free z))=
      replacementRead free a z := by
  rcases z with x | (x | ⟨r,x⟩) <;> rfl

theorem mixedRowRead_eq (free : Finset X) (S : Set free) [DecidablePred (fun i => i∈S)]
    (r : Fin 3) (a : ∀ y,A (mixedParent free y)) :
    Constraint.renameAssignment (mixedParent free) (mixedCopyName free S r)
      (mixedParent_copyName free S r) a=rowRead free S r (replacementRead free a) := by
  funext x
  unfold rowRead Constraint.renameAssignment
  rw [← replacementRead_embedding free a (copyName free S r x)]
  exact (castValue_trans (mixedParent_embedding free (copyName free S r x))
    (parent_copyName free S r x) (a (replacementEmbedding free (copyName free S r x))))

theorem originalRead_free (free : Finset X) (a : ∀ y,A (mixedParent free y)) (x : free) :
    originalRead free a x.val=backgroundRead free (replacementRead free a) x.val := by
  rw [backgroundRead_free free (replacementRead free a) x]
  rfl

theorem mixed_solutions_iff (U : System X A m) (V : System X A l) (free : Finset X)
    (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)] (a : ∀ y,A (mixedParent free y)) :
    a∈(mixedSystem U V free S).Solutions ↔
      originalRead free a∈U.Solutions ∧ replacementRead free a∈(replacement U V free S).Solutions := by
  rw [solutions_iff]
  change a∈(ConstraintList.system (mixedConstraints U V free S)).Solutions ↔ _
  rw [ConstraintList.solutions_iff]
  have hbackground : originalRead free a∈V.Solutions ↔
      backgroundRead free (replacementRead free a)∈V.Solutions := by
    constructor <;> intro h j
    · change (fun i => backgroundRead free (replacementRead free a) ((V.constraint j).scope i))∈_
      have heq : (fun i => backgroundRead free (replacementRead free a) ((V.constraint j).scope i))=
          (fun i => originalRead free a ((V.constraint j).scope i)) :=
        funext (fun i => (originalRead_free free a ⟨_,hV j i⟩).symm)
      rw [heq]
      exact h j
    · change (fun i => originalRead free a ((V.constraint j).scope i))∈_
      have heq : (fun i => originalRead free a ((V.constraint j).scope i))=
          (fun i => backgroundRead free (replacementRead free a) ((V.constraint j).scope i)) :=
        funext (fun i => originalRead_free free a ⟨_,hV j i⟩)
      rw [heq]
      exact h j
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j
      exact h _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_ofFn.mpr ⟨j,rfl⟩)))))
    · intro r j
      have hc := h _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_flatten.mpr ⟨mixedBodyConstraints U free S r,List.mem_ofFn.mpr ⟨r,rfl⟩,
          List.mem_ofFn.mpr ⟨j,rfl⟩⟩)))))
      rw [Constraint.renamed_satisfies_iff,mixedRowRead_eq] at hc
      exact hc
    · apply hbackground.mp
      intro j
      exact h _ (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩)))
  · rintro ⟨hU,hcopy,hV'⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        exact hU j
      · obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp hc
        obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hcs
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        rw [Constraint.renamed_satisfies_iff,mixedRowRead_eq]
        exact hcopy r j
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
      exact hbackground.mpr hV' j

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
