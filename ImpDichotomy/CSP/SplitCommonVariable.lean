import ImpDichotomy.CSP.SplitUnchangedCharacteristics

/-!
# An actual unchanged variable survives T1(T2)

A proper subdirect constraint with a selected coordinate must have a
different coordinate.  Injective original scopes give an actual other
variable.  Predicate retention preserves its proper reflexive semantic
fork, forcing an actual occurrence in T1(T2).  This proves source9.12(4).  The selected
occurrence itself excludes the false-nullary edge; no nullary-feasibility
assumption is silently inferred from cycle consistency.
-/

namespace ImpDichotomy.CSP.Relations

variable {I : Type} {A : I → Type}

theorem exists_ne_coordinate_of_proper_subdirect {R : Set (∀ i, A i)}
    (hsub : IsSubdirectRelation R) (hproper : R ≠ Set.univ) (i : I) : ∃ j : I, j ≠ i := by
  classical
  by_contra hnone
  have hall : ∀ j : I, j = i := by
    intro j
    by_contra hji
    exact hnone ⟨j, hji⟩
  apply hproper
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨b, hb, hbi⟩ := hsub i (a i)
  have heq : b = a := by
    funext j
    have hji := hall j
    subst j
    exact hbi
  exact heq ▸ hb

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m n k : ℕ} [DecidableEq X] [∀ y, Nonempty (A y)]
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ y, Finite (A y)]
    {x : X} (p q : OccurrenceAt P x)
    {Q : System (SplitVariable.Variable x) (fun y => A (SplitVariable.parent x y)) n}
    [∀ j, DecidableEq (Q.constraint j).Index]
    (G : ForkData Q (fun y => w (SplitVariable.parent x y)))

theorem exists_unchanged_occurrence_after_split
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcompatible : ∀ j, (Q.constraint j).Compatible (fun y => w (SplitVariable.parent x y))) :
    ∃ y : X, ∃ hy : y ≠ x, Nonempty (OccurrenceAt P y) ∧ Nonempty (OccurrenceAt Q (.inr ⟨y, hy⟩)) := by
  obtain ⟨i, hi⟩ := exists_ne_coordinate_of_proper_subdirect (F.subdirect p.val.constraint)
    (F.critical p.val.constraint).meet_irreducible.proper p.val.argument
  let y := (P.constraint p.val.constraint).scope i
  have hy : y ≠ x := by
    intro h
    exact hi (hinjP p.val.constraint (h.trans p.property.symm))
  let v : OccurrenceAt P y := ⟨⟨p.val.constraint, i⟩, rfl⟩
  obtain ⟨j, heq⟩ := F.split_original_retained p q hinjP D hP hcover hQ hcompatible p.val.constraint
  have hsem : (Q.constraint j).semanticFork (.inr ⟨y, hy⟩) = congruencePairs (F.congruenceAt v) := by
    rw [Constraint.semanticFork_eq_of_predicate_eq heq, SplitVariable.renamedConstraint,
      SplitVariable.semanticFork_renamed_other]
    ext a
    exact (F.congruenceAt_iff_semanticFork v (hinjP p.val.constraint) a.1 a.2).symm
  have hocc : Sum.inr ⟨y, hy⟩ ∈ (Q.constraint j).scopeVariables :=
    (Q.constraint j).occurs_of_proper_reflexive_semanticFork (.inr ⟨y, hy⟩)
      (fun a => by rw [hsem]; exact (F.congruenceAt v).setoid.refl a)
      (fun h => (F.irreducibleAt v).proper (hsem.symm.trans h))
  obtain ⟨a, ha⟩ := hocc
  let u : OccurrenceAt Q (.inr ⟨y, hy⟩) := ⟨⟨j, a⟩, ha⟩
  exact ⟨y, hy, ⟨v⟩, ⟨u⟩⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData
