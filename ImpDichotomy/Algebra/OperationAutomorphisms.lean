import ImpDichotomy.Algebra.TransitiveReflexiveRelations

/-!
# Operation automorphisms and the invariant orbit core

Intersect all automorphic preimages of a relation. The actual intersection
is compatible, totally reflexive when the original relation is, and
preserved by every operation automorphism. A transitive automorphism action
therefore lets the checked reflexive-fullness theorem apply.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n k : ℕ} {w : (Fin k → D) → D}

def IsOperationAutomorphism (w : (Fin k → D) → D) (e : Equiv.Perm D) : Prop :=
  ∀ a : Fin k → D, e (w a) = w (fun i => e (a i))

theorem IsOperationAutomorphism.refl : IsOperationAutomorphism w (Equiv.refl D) := fun _ => rfl

theorem IsOperationAutomorphism.trans {e f : Equiv.Perm D}
    (he : IsOperationAutomorphism w e) (hf : IsOperationAutomorphism w f) :
    IsOperationAutomorphism w (e.trans f) := by
  intro a
  change f (e (w a)) = w (fun i => f (e (a i)))
  rw [he, hf]

theorem IsOperationAutomorphism.symm {e : Equiv.Perm D} (he : IsOperationAutomorphism w e) :
    IsOperationAutomorphism w e.symm := by
  intro a
  apply e.injective
  rw [e.apply_symm_apply, he]
  exact congrArg w (funext (fun i => (e.apply_symm_apply (a i)).symm))

def automorphismCore (w : (Fin k → D) → D) (R : Set (Fin n → D)) : Set (Fin n → D) :=
  {a | ∀ e : Equiv.Perm D, IsOperationAutomorphism w e → (fun i => e (a i)) ∈ R}

theorem automorphismCore_subset (R : Set (Fin n → D)) : automorphismCore w R ⊆ R :=
  fun _ ha => ha (Equiv.refl D) IsOperationAutomorphism.refl

theorem automorphismCore_closed {R : Set (Fin n → D)}
    (hR : IsSubuniverse (powerOperation w) R) :
    IsSubuniverse (powerOperation w) (automorphismCore w R) := by
  intro a ha e he
  have hmem := hR (fun j i => e (a j i)) (fun j => ha j e he)
  have heq : (fun i => e (powerOperation w a i)) = powerOperation w (fun j i => e (a j i)) :=
    funext (fun i => he (fun j => a j i))
  exact heq.symm ▸ hmem

theorem automorphismCore_reflexive {R : Set (Fin n → D)}
    (hrefl : TotallyReflexive R) : TotallyReflexive (automorphismCore w R) := by
  intro a hnoninj e _
  apply hrefl
  intro hinj
  exact hnoninj hinj.of_comp

theorem automorphismCore_preserved {R : Set (Fin n → D)}
    {e : Equiv.Perm D} (he : IsOperationAutomorphism w e)
    {a : Fin n → D} (ha : a ∈ automorphismCore w R) :
    (fun i => e (a i)) ∈ automorphismCore w R :=
  fun f hf => ha (e.trans f) (he.trans hf)

theorem reflexive_full_of_transitive_operationAutomorphisms [Fintype D]
    (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (htransitive : ∀ a b : D, ∃ e : Equiv.Perm D, IsOperationAutomorphism w e ∧ e a = b)
    {R : Set (Fin n → D)} (hn : 3 ≤ n)
    (hR : IsSubuniverse (powerOperation w) R) (hrefl : TotallyReflexive R) : R = Set.univ := by
  have hcore := reflexive_full_of_transitive_preserving_permutations hw hk hn
    (automorphismCore_closed hR) (automorphismCore_reflexive hrefl) (by
      intro a b
      obtain ⟨e, he, hab⟩ := htransitive a b
      exact ⟨e, hab, fun _ hrow => automorphismCore_preserved he hrow⟩)
  exact Set.Subset.antisymm (Set.subset_univ _) (hcore ▸ automorphismCore_subset R)

end ImpDichotomy.Algebra.OperationClone
