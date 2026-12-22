import ImpDichotomy.CSP.NativeDomainRestrictions
import ImpDichotomy.CSP.PCFiniteIdentifications
import ImpDichotomy.CSP.ConnectedPrimeExtensions
import ImpDichotomy.CSP.RelationStructuralRestrictions

/-! # The actual independent-constraint algebra before identifying occurrences

Each constraint has its own literal relation tuple. An auxiliary assignment
provides values for unused variables; its occurring coordinates are ignored.
The chosen occurrence of each occurring variable gives its actual value
homomorphism. No formula solution algebra or occurrence-decoupling premise
is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m r : ℕ}

def System.IndependentCarrier (P : System X A m) : Type :=
  (∀ j : Fin m, (P.constraint j).relation) × (∀ x, A x)

def System.independentOperation (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) :
    (Fin r → P.IndependentCarrier) → P.IndependentCarrier :=
  Algebra.productOperation
    (Relations.productOperation (fun j => restrictedOperation (hP j)))
    (Relations.productOperation w)

def System.occurrenceHom (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) (o : Occurrence P) :
    OperationHom (P.independentOperation hP) (w o.var) where
  toFun a := (a.1 o.constraint).val o.argument
  map_operation := fun _ => rfl

noncomputable def System.chosenOccurrence (P : System X A m) {x : X} (hx : P.Occurs x) :
    OccurrenceAt P x := Classical.choice hx

noncomputable def System.independentValueHom (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) (x : X) :
    OperationHom (P.independentOperation hP) (w x) := by
  classical
  exact if hx : P.Occurs x then {
    toFun := fun a => castValue (P.chosenOccurrence hx).property
      (P.occurrenceHom hP (P.chosenOccurrence hx).val a)
    map_operation := fun args => castValue_basicOperation w (P.chosenOccurrence hx).property
      (fun i => P.occurrenceHom hP (P.chosenOccurrence hx).val (args i))
  } else {
    toFun := fun a => a.2 x
    map_operation := fun _ => rfl
  }

theorem System.independentValueHom_of_occurs (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    {x : X} (hx : P.Occurs x) (a : P.IndependentCarrier) :
    P.independentValueHom hP x a = castValue (P.chosenOccurrence hx).property
      (P.occurrenceHom hP (P.chosenOccurrence hx).val a) := by
  classical
  simp only [independentValueHom,dif_pos hx]

theorem System.independentValueHom_of_not_occurs (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    {x : X} (hx : ¬P.Occurs x) (a : P.IndependentCarrier) :
    P.independentValueHom hP x a = a.2 x := by
  classical
  simp only [independentValueHom,dif_neg hx]

def System.independentSolutionTuple (P : System X A m) {a : ∀ x, A x} (ha : a ∈ P.Solutions) :
    P.IndependentCarrier := (fun j => ⟨fun i => a ((P.constraint j).scope i),ha j⟩,a)

theorem System.independentValueHom_solution (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    {a : ∀ x, A x} (ha : a ∈ P.Solutions) (x : X) :
    P.independentValueHom hP x (P.independentSolutionTuple ha) = a x := by
  classical
  by_cases hx : P.Occurs x
  · rw [P.independentValueHom_of_occurs hP hx]
    exact castValue_assignment _ a
  · exact P.independentValueHom_of_not_occurs hP hx _

theorem System.independentOperation_special (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    (hw : ∀ x, IsSpecialWeakNearUnanimity (w x)) :
    IsSpecialWeakNearUnanimity (P.independentOperation hP) :=
  Algebra.productOperation_isSpecialWeakNearUnanimity
    (Relations.productOperation_special _ (fun j => restrictedOperation_isSpecialWeakNearUnanimity
      (hP j) (Relations.productOperation_special _ (fun i => hw ((P.constraint j).scope i)))))
    (Relations.productOperation_special w hw)

theorem System.occurrenceHom_surjective (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    (hone : P.IsOneConsistentOn (fun _ => Set.univ))
    {a : ∀ x, A x} (ha : a ∈ P.Solutions) (o : Occurrence P) :
    Function.Surjective (P.occurrenceHom hP o) := by
  classical
  intro b
  obtain ⟨t,ht,_,_,hti⟩ := hone o.constraint o.argument b trivial
  let base := P.independentSolutionTuple ha
  exact ⟨(Function.update base.1 o.constraint ⟨t,ht⟩,base.2),by
    simpa only [occurrenceHom,Function.update_self] using hti⟩

theorem System.independentValueHom_surjective (P : System X A m)
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    (hone : P.IsOneConsistentOn (fun _ => Set.univ))
    {a : ∀ x, A x} (ha : a ∈ P.Solutions) (x : X) :
    Function.Surjective (P.independentValueHom hP x) := by
  classical
  intro b
  by_cases hx : P.Occurs x
  · let o := P.chosenOccurrence hx
    obtain ⟨row,hrow⟩ := P.occurrenceHom_surjective hP hone ha o.val (castValue o.property.symm b)
    refine ⟨row,?_⟩
    rw [P.independentValueHom_of_occurs hP hx,hrow,castValue_symm_right]
  · let row : P.IndependentCarrier := ((P.independentSolutionTuple ha).1,Function.update a x b)
    exact ⟨row,by rw [P.independentValueHom_of_not_occurs hP hx]; exact Function.update_self x b a⟩

end ImpDichotomy.CSP.Heterogeneous
