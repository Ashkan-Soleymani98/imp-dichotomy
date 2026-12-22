import ImpDichotomy.CSP.ParentQuadConstraints
import ImpDichotomy.CSP.ConstraintListSystems
import ImpDichotomy.CSP.ConstraintForkSemantics

/-!
# The literal three-fresh-variable bridge insertion

Only the selected constraint renames its chosen variable to the fresh
name `0`.  Fresh names `1` and `2` are the last bridge pair.  The open
system adds the actual four-argument bridge table; the full system adds
the actual binary congruence constraint as well.
-/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ}

abbrev Variable (X : Type) := X ⊕ Fin 3

def parent (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index) : Variable X → X
  | .inl x => x
  | .inr _ => (P.constraint selected).scope i

def rename [DecidableEq X] (P : System X A m) (selected : Fin m)
    (i : (P.constraint selected).Index) (x : X) : Variable X :=
  if x = (P.constraint selected).scope i then .inr 0 else .inl x

theorem parent_rename [DecidableEq X] (P : System X A m) (selected : Fin m)
    (i : (P.constraint selected).Index) (x : X) :
    parent P selected i (rename P selected i x) = x := by
  unfold rename
  split_ifs with h
  · exact h.symm
  · rfl

def oldRead (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)
    (a : ∀ z : Variable X, A (parent P selected i z)) : ∀ x, A x := fun x => a (.inl x)

def extend (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)
    (a : ∀ x, A x) (b u v : A ((P.constraint selected).scope i)) :
    ∀ z : Variable X, A (parent P selected i z)
  | .inl x => a x
  | .inr j => ![b, u, v] j

def originalConstraint [DecidableEq X] (P : System X A m) (selected : Fin m)
    (i : (P.constraint selected).Index) (j : Fin m) :
    Constraint (Variable X) (fun z => A (parent P selected i z)) :=
  if j = selected then
    (P.constraint selected).renameVariables (parent P selected i) (rename P selected i) (parent_rename P selected i)
  else (P.constraint j).renameVariables (parent P selected i) Sum.inl (fun _ => rfl)

def bridgeConstraint (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)
    (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))) :
    Constraint (Variable X) (fun z => A (parent P selected i z)) :=
  parentQuadConstraint (parent P selected i) ((P.constraint selected).scope i)
    (.inl ((P.constraint selected).scope i)) (.inr 0) (.inr 1) (.inr 2) rfl rfl rfl rfl B

def diagonalConstraint (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)
    (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))) :
    Constraint (Variable X) (fun z => A (parent P selected i z)) :=
  parentPairConstraint (parent P selected i) ((P.constraint selected).scope i)
    (.inr 1) (.inr 2) rfl rfl δ

def openConstraints [DecidableEq X] (P : System X A m) (selected : Fin m)
    (i : (P.constraint selected).Index)
    (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))) :=
  List.ofFn (originalConstraint P selected i) ++ [bridgeConstraint P selected i B]

def fullConstraints [DecidableEq X] (P : System X A m) (selected : Fin m)
    (i : (P.constraint selected).Index)
    (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))))
    (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))) :=
  openConstraints P selected i B ++ [diagonalConstraint P selected i δ]

def openSystem [DecidableEq X] (P : System X A m) (selected : Fin m)
    (i : (P.constraint selected).Index)
    (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))) :=
  ConstraintList.system (openConstraints P selected i B)

def fullSystem [DecidableEq X] (P : System X A m) (selected : Fin m)
    (i : (P.constraint selected).Index)
    (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))))
    (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))) :=
  ConstraintList.system (fullConstraints P selected i B δ)

variable [DecidableEq X] (P : System X A m) (selected : Fin m)
  (i : (P.constraint selected).Index) [DecidableEq (P.constraint selected).Index]
  (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
    (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))))

omit [DecidableEq (P.constraint selected).Index] in
theorem openConstraints_length : (openConstraints P selected i B).length = m + 1 := by
  simp only [openConstraints, List.length_append, List.length_ofFn, List.length_singleton]

omit [DecidableEq (P.constraint selected).Index] in
theorem fullConstraints_length (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))) :
    (fullConstraints P selected i B δ).length = m + 2 := by
  simp only [fullConstraints, List.length_append, openConstraints_length, List.length_singleton]

omit [DecidableEq (P.constraint selected).Index] in
theorem renamedAssignment_eq_update (a : ∀ z : Variable X, A (parent P selected i z)) :
    Constraint.renameAssignment (parent P selected i) (rename P selected i) (parent_rename P selected i) a =
      Function.update (oldRead P selected i a) ((P.constraint selected).scope i) (a (.inr 0)) := by
  funext x
  by_cases hx : x = (P.constraint selected).scope i
  · subst x
    have he : rename P selected i ((P.constraint selected).scope i) = .inr 0 := if_pos rfl
    change castValue (parent_rename P selected i _) (a (rename P selected i _)) = _
    rw [Function.update_self]
    change castValue (A := A) (congrArg (parent P selected i) he)
      (a (rename P selected i ((P.constraint selected).scope i))) = _
    rw [castValue_comp (parent P selected i) he (a (rename P selected i ((P.constraint selected).scope i)))]
    exact castValue_assignment he a
  · have he : rename P selected i x = .inl x := if_neg hx
    change castValue (parent_rename P selected i _) (a (rename P selected i _)) = _
    rw [Function.update_of_ne hx]
    change castValue (A := A) (congrArg (parent P selected i) he) (a (rename P selected i x)) = _
    rw [castValue_comp (parent P selected i) he (a (rename P selected i x))]
    exact castValue_assignment he a

theorem original_selected_satisfies_iff (hinj : Function.Injective (P.constraint selected).scope)
    (a : ∀ z : Variable X, A (parent P selected i z)) :
    (originalConstraint P selected i selected).Satisfies a ↔
      Function.update (fun j => oldRead P selected i a ((P.constraint selected).scope j)) i (a (.inr 0)) ∈
        (P.constraint selected).relation := by
  rw [originalConstraint, if_pos rfl, Constraint.renamed_satisfies_iff, renamedAssignment_eq_update]
  change (fun j => Function.update (oldRead P selected i a) ((P.constraint selected).scope i)
    (a (.inr 0)) ((P.constraint selected).scope j)) ∈ _ ↔ _
  rw [(P.constraint selected).scopeTuple_update hinj]

omit [DecidableEq (P.constraint selected).Index] in
theorem original_other_satisfies_iff (j : Fin m) (hj : j ≠ selected)
    (a : ∀ z : Variable X, A (parent P selected i z)) :
    (originalConstraint P selected i j).Satisfies a ↔ (P.constraint j).Satisfies (oldRead P selected i a) := by
  rw [originalConstraint, if_neg hj]
  rfl

theorem open_solutions_iff (hinj : Function.Injective (P.constraint selected).scope)
    (a : ∀ z : Variable X, A (parent P selected i z)) :
    a ∈ (openSystem P selected i B).Solutions ↔
      (∀ j, j ≠ selected → (P.constraint j).Satisfies (oldRead P selected i a)) ∧
      Function.update (fun j => oldRead P selected i a ((P.constraint selected).scope j)) i (a (.inr 0)) ∈
        (P.constraint selected).relation ∧
      ((oldRead P selected i a ((P.constraint selected).scope i), a (.inr 0)), (a (.inr 1), a (.inr 2))) ∈ B := by
  unfold openSystem
  rw [ConstraintList.solutions_iff]
  constructor
  · intro ha
    have horig : ∀ j, (originalConstraint P selected i j).Satisfies a := by
      intro j
      exact ha _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    refine ⟨fun j hj => (original_other_satisfies_iff P selected i j hj a).mp (horig j),
      (original_selected_satisfies_iff P selected i hinj a).mp (horig selected), ?_⟩
    exact ha _ (List.mem_append_right _ (List.mem_singleton_self _))
  · rintro ⟨hother, hsel, hB⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      by_cases hj : j = selected
      · subst j
        exact (original_selected_satisfies_iff P selected i hinj a).mpr hsel
      · exact (original_other_satisfies_iff P selected i j hj a).mpr (hother j hj)
    · rw [List.mem_singleton] at hc
      subst c
      exact hB

omit [DecidableEq (P.constraint selected).Index] in
theorem full_solutions_iff
    (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))
    (a : ∀ z : Variable X, A (parent P selected i z)) :
    a ∈ (fullSystem P selected i B δ).Solutions ↔
      a ∈ (openSystem P selected i B).Solutions ∧ (a (.inr 1), a (.inr 2)) ∈ δ := by
  unfold fullSystem openSystem
  rw [ConstraintList.solutions_iff, ConstraintList.solutions_iff]
  constructor
  · intro ha
    exact ⟨fun c hc => ha c (List.mem_append_left _ hc),
      ha _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
  · rintro ⟨ha, hδ⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ha c hc
    · rw [List.mem_singleton] at hc
      subst c
      exact hδ

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion
