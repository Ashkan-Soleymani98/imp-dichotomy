import ImpDichotomy.CSP.PrimeConstraintExtensions

/-!
# Replacing one actual heterogeneous constraint by its prime extension

Constraints have explicit finite argument types and scope maps; repeated
scope variables receive the same assigned value.  A replacement introduces
one fresh variable, keeps exactly the original indexed constraint family,
and changes only the selected relation.  The new solution relation and
its zero section are proved directly, including unused variables and
nullary constraints.  These predicate-level finite systems do not assert
an implementation or a running-time bound for relation tables.
-/

namespace ImpDichotomy.CSP.Heterogeneous

structure Constraint (X : Type) (A : X → Type) where
  Index : Type
  enumeration : Fintype Index
  scope : Index → X
  relation : Set (∀ i, A (scope i))

instance {X : Type} {A : X → Type} (c : Constraint X A) : Fintype c.Index := c.enumeration

namespace Constraint

variable {X : Type} {A : X → Type}

def Satisfies (c : Constraint X A) (a : ∀ x, A x) : Prop :=
  (fun i => a (c.scope i)) ∈ c.relation

def withRelation (c : Constraint X A) (R : Set (∀ i, A (c.scope i))) : Constraint X A :=
  {c with relation := R}

end Constraint

structure System (X : Type) (A : X → Type) (m : ℕ) where
  constraint : Fin m → Constraint X A

namespace System

variable {X : Type} {A : X → Type} {m : ℕ}

def Solutions (P : System X A m) : Set (∀ x, A x) :=
  {a | ∀ j, (P.constraint j).Satisfies a}

def replaceRelation (P : System X A m) (j : Fin m)
    (R : Set (∀ i, A ((P.constraint j).scope i))) : System X A m where
  constraint := fun q => if q = j then (P.constraint j).withRelation R else P.constraint q

end System

variable {X K : Type} {A : X → Type} {m : ℕ}

def ExtendedCarrier (A : X → Type) (K : Type) : X ⊕ Unit → Type :=
  Sum.elim A (fun _ => K)

def extendAssignment (a : ∀ x, A x) (z : K) : ∀ x, ExtendedCarrier A K x :=
  fun x => match x with
    | .inl y => a y
    | .inr _ => z

def originalAssignment (a : ∀ x, ExtendedCarrier A K x) : ∀ x, A x := fun x => a (.inl x)

def addedValue (a : ∀ x, ExtendedCarrier A K x) : K := a (.inr ())

@[simp]
theorem originalAssignment_extend (a : ∀ x, A x) (z : K) :
    originalAssignment (extendAssignment a z) = a := rfl

@[simp]
theorem addedValue_extend (a : ∀ x, A x) (z : K) : addedValue (extendAssignment a z) = z := rfl

@[simp]
theorem extend_original_added (a : ∀ x, ExtendedCarrier A K x) :
    extendAssignment (originalAssignment a) (addedValue a) = a := by
  funext x
  cases x with
  | inl x => rfl
  | inr x => cases x; rfl

def liftConstraint (c : Constraint X A) : Constraint (X ⊕ Unit) (ExtendedCarrier A K) where
  Index := c.Index
  enumeration := c.enumeration
  scope := fun i => .inl (c.scope i)
  relation := c.relation

@[simp]
theorem liftConstraint_satisfies (c : Constraint X A) (a : ∀ x, ExtendedCarrier A K x) :
    (liftConstraint c).Satisfies a ↔ c.Satisfies (originalAssignment a) := Iff.rfl

def extendedConstraint (c : Constraint X A) (ζ : Set ((∀ i, A (c.scope i)) × K)) :
    Constraint (X ⊕ Unit) (ExtendedCarrier A K) where
  Index := c.Index ⊕ Unit
  enumeration := inferInstance
  scope := Sum.elim (fun i => .inl (c.scope i)) (fun _ => .inr ())
  relation := {a | ((fun i => a (.inl i)), a (.inr ())) ∈ ζ}

@[simp]
theorem extendedConstraint_satisfies (c : Constraint X A)
    (ζ : Set ((∀ i, A (c.scope i)) × K)) (a : ∀ x, ExtendedCarrier A K x) :
    (extendedConstraint c ζ).Satisfies a ↔
      ((fun i => originalAssignment a (c.scope i)), addedValue a) ∈ ζ := Iff.rfl

/-- The indexed family has exactly `m` constraints; only `selected` changes. -/
def primeReplacement (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)) :
    System (X ⊕ Unit) (ExtendedCarrier A K) m where
  constraint := fun j => if j = selected then extendedConstraint (P.constraint selected) ζ
    else liftConstraint (P.constraint j)

@[simp]
theorem primeReplacement_selected (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)) :
    (primeReplacement P selected ζ).constraint selected = extendedConstraint (P.constraint selected) ζ :=
  if_pos rfl

theorem primeReplacement_other (P : System X A m) (selected j : Fin m) (hne : j ≠ selected)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)) :
    (primeReplacement P selected ζ).constraint j = liftConstraint (P.constraint j) := if_neg hne

theorem primeReplacement_solutions (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K))
    (a : ∀ x, ExtendedCarrier A K x) :
    a ∈ (primeReplacement P selected ζ).Solutions ↔
      ((fun i => originalAssignment a ((P.constraint selected).scope i)), addedValue a) ∈ ζ ∧
      ∀ j, j ≠ selected → (P.constraint j).Satisfies (originalAssignment a) := by
  constructor
  · intro ha
    refine ⟨?_, ?_⟩
    · have h := ha selected
      rw [primeReplacement_selected] at h
      exact h
    · intro j hne
      have h := ha j
      rw [primeReplacement_other P selected j hne] at h
      exact h
  · rintro ⟨hselected, hother⟩ j
    by_cases hj : j = selected
    · subst j
      rw [primeReplacement_selected]
      exact hselected
    · rw [primeReplacement_other P selected j hj]
      exact hother j hj

/-- Zero-section semantics for the original, unchanged assignments. -/
theorem primeReplacement_zero_section [Zero K] (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K))
    (hzero : ∀ t, (t, 0) ∈ ζ ↔ t ∈ (P.constraint selected).relation)
    (a : ∀ x, A x) :
    extendAssignment a (0 : K) ∈ (primeReplacement P selected ζ).Solutions ↔ a ∈ P.Solutions := by
  rw [primeReplacement_solutions]
  simp only [originalAssignment_extend, addedValue_extend, hzero]
  constructor
  · rintro ⟨hselected, hother⟩ j
    by_cases hj : j = selected
    · subst j; exact hselected
    · exact hother j hj
  · intro ha
    exact ⟨ha selected, fun j _ => ha j⟩

/-- Existentially forgetting only the new variable yields the actual weakened instance. -/
theorem primeReplacement_projection (P : System X A m) (selected : Fin m)
    (ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)) (a : ∀ x, A x) :
    (∃ z : K, extendAssignment a z ∈ (primeReplacement P selected ζ).Solutions) ↔
      a ∈ (P.replaceRelation selected (Prod.fst '' ζ)).Solutions := by
  constructor
  · rintro ⟨z, hz⟩ j
    rcases (primeReplacement_solutions P selected ζ _).mp hz with ⟨hs, ho⟩
    change (if j = selected then (P.constraint selected).withRelation (Prod.fst '' ζ)
      else P.constraint j).Satisfies a
    split_ifs with hj
    · exact ⟨(_, z), hs, rfl⟩
    · exact ho j hj
  · intro ha
    have hs := ha selected
    change (if selected = selected then (P.constraint selected).withRelation (Prod.fst '' ζ)
      else P.constraint selected).Satisfies a at hs
    rw [if_pos rfl] at hs
    obtain ⟨t, ht, heq⟩ := hs
    refine ⟨t.2, (primeReplacement_solutions P selected ζ _).mpr ⟨?_, ?_⟩⟩
    · change ((fun i => a ((P.constraint selected).scope i)), t.2) ∈ ζ
      change t.1 = (fun i => a ((P.constraint selected).scope i)) at heq
      rw [← heq]
      exact ht
    · intro j hne
      have h := ha j
      change (if j = selected then (P.constraint selected).withRelation (Prod.fst '' ζ)
        else P.constraint j).Satisfies a at h
      rw [if_neg hne] at h
      exact h

/-- There is exactly one additional variable, also for an empty original variable set. -/
theorem primeReplacement_variable_count [Fintype X] :
    Fintype.card (X ⊕ Unit) = Fintype.card X + 1 := by simp

/-- Exactly one additional argument occurs in the selected constraint. -/
theorem extendedConstraint_argument_count (c : Constraint X A)
    (ζ : Set ((∀ i, A (c.scope i)) × K)) :
    Fintype.card (extendedConstraint c ζ).Index = Fintype.card c.Index + 1 := by
  change Fintype.card (c.Index ⊕ Unit) = _
  simp

end ImpDichotomy.CSP.Heterogeneous
