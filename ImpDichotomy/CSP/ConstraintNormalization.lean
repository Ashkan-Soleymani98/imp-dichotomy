import ImpDichotomy.CSP.ExpandedCoverComposition

/-!
# Actual normalization inside each original constraint scope

A support is minimized only among subsets of the original physical scope.
Its actual projected predicate has no dummy coordinates.  The resulting
finite constraint has injective scope, is compatible, has exactly the
original predicate, and is weaker or equivalent to the original.  Raw
repeated positions and unused ambient variables are handled by actual
assignment predicates rather than by inconsistent raw tuples.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} [Fintype I] [DecidableEq I]

theorem exists_support_noDummy_within {R : Set (∀ i, A i)} (S₀ : Finset I)
    (h₀ : SupportedOn R S₀) :
    ∃ S : Finset I, S ⊆ S₀ ∧ SupportedOn R S ∧ NoDummy (projectRelation R S) := by
  classical
  let supports : Set (Finset I) := {S | S ⊆ S₀ ∧ SupportedOn R S}
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image supports Finset.card
    (Set.toFinite _) ⟨S₀, Finset.Subset.refl _, h₀⟩
  refine ⟨S, hS.1, hS.2, ?_⟩
  intro i
  have hnot : ¬SupportedOn R (S.erase i.val) := by
    intro herase
    have hle := hmin (S.erase i.val) ⟨fun j hj => hS.1 (Finset.mem_of_mem_erase hj), herase⟩
    have hlt := Finset.card_erase_lt_of_mem i.property
    omega
  unfold SupportedOn at hnot
  push_neg at hnot
  obtain ⟨a, b, hab, hne⟩ := hnot
  have hex : ∃ a b : ∀ j, A j, a ∉ R ∧ b ∈ R ∧
      ∀ j ∈ S.erase i.val, a j = b j := by
    rcases hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨b, a, hb, ha, fun j hj => (hab j hj).symm⟩
    · exact ⟨a, b, ha, hb, hab⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hex
  refine ⟨restrictTuple S a, fun h => ha ((hS.2.mem_project_iff a).mp h), b i.val, ?_⟩
  have heq : Function.update (restrictTuple S a) i (b i.val) = restrictTuple S b := by
    funext j
    by_cases hji : j = i
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hji]
      exact hab j.val (Finset.mem_erase.mpr ⟨fun h => hji (Subtype.ext h), j.property⟩)
  rw [heq]
  exact ⟨b, hb, rfl⟩

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Algebra Relations

variable {X : Type} {A : X → Type} {k : ℕ} [Fintype X] [DecidableEq X]

def onVariables (S : Finset X) (R : Set (∀ x : S, A x.val)) : Constraint X A where
  Index := S
  enumeration := inferInstance
  scope := Subtype.val
  relation := R

omit [Fintype X] [DecidableEq X] in
theorem onVariables_scope_injective (S : Finset X) (R : Set (∀ x : S, A x.val)) :
    Function.Injective (onVariables S R).scope := Subtype.val_injective

omit [Fintype X] in
theorem predicate_supportedOn_scope (c : Constraint X A) :
    SupportedOn c.predicate (Finset.univ.image c.scope) := by
  intro a b hab
  exact c.satisfies_congr_on_scope (fun i => hab (c.scope i)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

/-- The normalization data is an actual finite physical scope and actual
local table.  Compatibility, exact predicate and original-scope weakening
are all proved, rather than supplied by a normalization interface. -/
theorem exists_normalized (c : Constraint X A) (w : ∀ x, (Fin k → A x) → A x)
    (hc : c.Compatible w) :
    ∃ S : Finset X, ∃ R : Set (∀ x : S, A x.val),
      IsSubuniverse (productOperation (fun x : S => w x.val)) R ∧ NoDummy R ∧
      (onVariables S R).WeakerOrEquivalent c ∧ (onVariables S R).predicate = c.predicate := by
  classical
  obtain ⟨S, hSsub, hsupport, hno⟩ := exists_support_noDummy_within
    (Finset.univ.image c.scope) c.predicate_supportedOn_scope
  refine ⟨S, projectRelation c.predicate S, projectRelation_closed w (predicate_closed hc) S, hno, ?_, ?_⟩
  · constructor
    · rintro x ⟨i, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hSsub i.property)
      exact ⟨j, hj⟩
    · intro a ha
      exact ⟨a, ha, rfl⟩
  · ext a
    exact hsupport.mem_project_iff a

end ImpDichotomy.CSP.Heterogeneous.Constraint
