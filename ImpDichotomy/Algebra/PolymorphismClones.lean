import ImpDichotomy.Algebra.InvariantRelations

/-! The actual clone of all operations preserving a specified relation. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X : Type}

def polymorphisms (R : Set (X → D)) : OperationClone D where
  operations := fun _ f => {g | IsSubuniverse (powerOperation g) R} f
  projections := by
    intro n i a ha
    exact ha i
  composition := by
    intro n m f g hf hg a ha
    exact hf (fun j => powerOperation (g j) a) (fun j => hg j a ha)

theorem polymorphisms_invariant (R : Set (X → D)) : (polymorphisms R).Invariant R :=
  fun _ _ h => h

theorem unary_mem_polymorphisms {R : Set (X → D)} (u : D → D)
    (hu : ∀ a ∈ R, (fun i => u (a i)) ∈ R) :
    (fun a : Fin 1 → D => u (a 0)) ∈ (polymorphisms R).operations 1 :=
  fun a ha => hu (a 0) (ha 0)

end ImpDichotomy.Algebra.OperationClone
