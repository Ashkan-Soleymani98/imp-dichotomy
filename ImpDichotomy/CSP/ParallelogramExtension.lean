import ImpDichotomy.CSP.KeyCoverConjunction

/-!
# The full parallelogram property and its explicit three-corner extension

A partition may contain any set of coordinates, exactly accounting for
all variable permutations in source 6.4.  The extension is the actual
three-corner existential formula used in source 9.9.  It is compatible,
contains the original relation, and is strictly larger precisely when
that partition witnesses failure of the parallelogram property.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ}

def splice (S : Set I) [DecidablePred (fun i => i ∈ S)] (a b : ∀ i, A i) : ∀ i, A i :=
  fun i => if i ∈ S then a i else b i

@[simp] theorem splice_self (S : Set I) [DecidablePred (fun i => i ∈ S)] (a : ∀ i, A i) :
    splice S a a = a := by
  funext i
  simp only [splice, ite_self]

def ParallelogramAt (R : Set (∀ i, A i)) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] : Prop :=
  ∀ a b : ∀ i, A i, splice S a b ∈ R → splice S b a ∈ R → b ∈ R → a ∈ R

/-- The full source property, for all coordinate partitions. -/
def HasParallelogramProperty (R : Set (∀ i, A i)) : Prop :=
  ∀ (S : Set I) [DecidablePred (fun i => i ∈ S)], ParallelogramAt R S

def parallelogramExtension (R : Set (∀ i, A i)) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] : Set (∀ i, A i) :=
  {a | ∃ b, splice S a b ∈ R ∧ splice S b a ∈ R ∧ b ∈ R}

theorem subset_parallelogramExtension (R : Set (∀ i, A i)) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] : R ⊆ parallelogramExtension R S := by
  intro a ha
  exact ⟨a, (splice_self S a).symm ▸ ha, (splice_self S a).symm ▸ ha, ha⟩

theorem parallelogramAt_iff_extension_eq (R : Set (∀ i, A i)) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] : ParallelogramAt R S ↔ parallelogramExtension R S = R := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro a ⟨b, hab, hba, hb⟩
      exact h a b hab hba hb
    · exact subset_parallelogramExtension R S
  · intro heq a b hab hba hb
    exact (Eq.to_iff (congrArg (fun T => a ∈ T) heq)).mp ⟨b, hab, hba, hb⟩

theorem parallelogramExtension_strict_of_failure {R : Set (∀ i, A i)} {S : Set I}
    [DecidablePred (fun i => i ∈ S)] (hnot : ¬ParallelogramAt R S) :
    R ⊂ parallelogramExtension R S := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨subset_parallelogramExtension R S, ?_⟩
  intro heq
  exact hnot ((parallelogramAt_iff_extension_eq R S).mpr heq.symm)

theorem splice_productOperation (w : ∀ i, (Fin k → A i) → A i) (S : Set I)
    [DecidablePred (fun i => i ∈ S)] (a b : Fin k → ∀ i, A i) :
    splice S (productOperation w a) (productOperation w b) =
      productOperation w (fun j => splice S (a j) (b j)) := by
  funext i
  by_cases hi : i ∈ S <;> simp only [splice, productOperation, hi, if_true, if_false]

theorem parallelogramExtension_closed (w : ∀ i, (Fin k → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R)
    (S : Set I) [DecidablePred (fun i => i ∈ S)] :
    IsSubuniverse (productOperation w) (parallelogramExtension R S) := by
  classical
  intro a ha
  choose b hab hba hb using ha
  refine ⟨productOperation w b, ?_, ?_, hR b hb⟩
  · rw [splice_productOperation]
    exact hR _ hab
  · rw [splice_productOperation]
    exact hR _ hba

/-- Every singleton-coordinate fork rectangle is an instance of the full
parallelogram property, as asserted after the source definition. -/
theorem HasParallelogramProperty.rectangular [DecidableEq I]
    {R : Set (∀ i, A i)} (hR : HasParallelogramProperty R) : IsRectangular R := by
  intro i a ha b hab
  obtain ⟨t, ht, hti, htup⟩ := hab
  have hleft : splice ({i} : Set I) (Function.update a i b) t = Function.update t i b := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [splice]
    · simp only [splice, Set.mem_singleton_iff, hji, if_false, Function.update_of_ne hji]
  have hright : splice ({i} : Set I) t (Function.update a i b) = a := by
    funext j
    by_cases hji : j = i
    · subst j
      simpa only [splice, Set.mem_singleton_iff, if_true] using hti
    · simp only [splice, Set.mem_singleton_iff, hji, if_false, Function.update_of_ne hji]
  exact hR {i} (Function.update a i b) t (hleft.symm ▸ htup) (hright.symm ▸ ha) ht

end ImpDichotomy.CSP.Relations
