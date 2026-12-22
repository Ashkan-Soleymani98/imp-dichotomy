import ImpDichotomy.CSP.IndependentConstraintAlgebras

/-! # Literal occurrence identifications reconstruct native system solutions

Only nonchosen occurrences are identified with the chosen occurrence of
their parent variable. Thus every actual identification belongs to a
genuinely repeated original variable. Equalized independent tuples and
original assignments have exactly the same solution semantics.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {m r : ℕ}

instance occurrenceFinite (P : System X A m) : Finite (Occurrence P) :=
  Finite.of_injective (fun o => (⟨o.constraint,o.argument⟩ : (j : Fin m) × (P.constraint j).Index)) (by
    intro o o' h
    cases o
    cases o'
    cases h
    rfl)

def System.RepeatedVariable (P : System X A m) (x : X) : Prop :=
  ∃ o o' : Occurrence P, o.var = x ∧ o'.var = x ∧ o ≠ o'

noncomputable def System.MergeOccurrence (P : System X A m) : Type :=
  {o : Occurrence P | o ≠ (P.chosenOccurrence (show P.Occurs o.var from ⟨⟨o,rfl⟩⟩)).val}

noncomputable instance mergeOccurrenceFinite (P : System X A m) : Finite P.MergeOccurrence :=
  inferInstanceAs (Finite {o : Occurrence P | o ≠
    (P.chosenOccurrence (show P.Occurs o.var from ⟨⟨o,rfl⟩⟩)).val})

noncomputable instance mergeOccurrenceFintype (P : System X A m) : Fintype P.MergeOccurrence :=
  Fintype.ofFinite _

theorem System.mergeOccurrence_repeated (P : System X A m) (o : P.MergeOccurrence) :
    P.RepeatedVariable o.val.var :=
  ⟨o.val,(P.chosenOccurrence (show P.Occurs o.val.var from ⟨⟨o.val,rfl⟩⟩)).val,
    rfl,(P.chosenOccurrence _).property,o.property⟩

variable [Fintype X] [∀ x, Fintype (A x)]

noncomputable instance independentCarrierFintype (P : System X A m) : Fintype P.IndependentCarrier := by
  classical
  letI : ∀ j : Fin m, Fintype (P.constraint j).relation := fun _ => Fintype.ofFinite _
  exact inferInstanceAs (Fintype ((∀ j : Fin m, (P.constraint j).relation) × (∀ x, A x)))

noncomputable def System.mergeLeftHom (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) (o : P.MergeOccurrence) :
    OperationHom (P.independentOperation hP) (w o.val.var) := P.occurrenceHom hP o.val

noncomputable def System.mergeRightHom (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) (o : P.MergeOccurrence) :
    OperationHom (P.independentOperation hP) (w o.val.var) := P.independentValueHom hP o.val.var

noncomputable def System.identifiedTuples (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) : Set P.IndependentCarrier := by
  classical
  exact finiteHomEqualizer (P.mergeLeftHom hP) (P.mergeRightHom hP) Finset.univ

theorem System.identifiedTuples_closed (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) :
    IsSubuniverse (P.independentOperation hP) (P.identifiedTuples hP) := by
  classical
  exact finiteHomEqualizer_closed _ _ _

theorem System.identifiedTuple_occurrence_value (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    (a : P.identifiedTuples hP) (o : Occurrence P) :
    P.occurrenceHom hP o a.val = P.independentValueHom hP o.var a.val := by
  classical
  let hx : P.Occurs o.var := ⟨⟨o,rfl⟩⟩
  by_cases hne : o ≠ (P.chosenOccurrence hx).val
  · exact a.property ⟨o,hne⟩ (Finset.mem_univ _)
  · have ho : P.chosenOccurrence hx = (⟨o,rfl⟩ : OccurrenceAt P o.var) :=
      Subtype.ext (not_ne_iff.mp hne).symm
    rw [P.independentValueHom_of_occurs hP hx,ho]
    rfl

theorem System.identifiedTuple_solution (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    (a : P.identifiedTuples hP) :
    (fun x => P.independentValueHom hP x a.val) ∈ P.Solutions := by
  intro j
  have heq : (fun i => P.independentValueHom hP ((P.constraint j).scope i) a.val) =
      (a.val.1 j).val := funext (fun i => (P.identifiedTuple_occurrence_value hP a ⟨j,i⟩).symm)
  change (fun i => P.independentValueHom hP ((P.constraint j).scope i) a.val) ∈ _
  rw [heq]
  exact (a.val.1 j).property

theorem System.independentSolutionTuple_identified (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    {a : ∀ x, A x} (ha : a ∈ P.Solutions) :
    P.independentSolutionTuple ha ∈ P.identifiedTuples hP := by
  classical
  intro o _
  change P.occurrenceHom hP o.val (P.independentSolutionTuple ha) =
    P.independentValueHom hP o.val.var (P.independentSolutionTuple ha)
  rw [P.independentValueHom_solution hP ha]
  rfl

end ImpDichotomy.CSP.Heterogeneous
