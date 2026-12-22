import ImpDichotomy.CSP.HeterogeneousRenaming

/-!
# The literal finite component-copy construction underlying T3

Keep original names, add one fresh name for each selected variable, rename
outside constraints through the fresh-name section, and append the covered
component and binary links.  Every constraint has an actual finite index
and table.  The constraint count is exactly the original count plus the
component-list length plus the link-list length.  Repeated component
entries, nullaries, and unused variables retain their literal semantics.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ComponentCopy

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]

abbrev Variable (selected : Finset X) := X ⊕ selected

def parent (selected : Finset X) : Variable selected → X
  | .inl x => x
  | .inr x => x.val

def copy (selected : Finset X) (x : X) : Variable selected :=
  if hx : x ∈ selected then .inr ⟨x, hx⟩ else .inl x

omit [DecidableEq X] in
@[simp] theorem parent_old (selected : Finset X) (x : X) :
    parent selected (.inl x) = x := rfl

@[simp] theorem parent_copy (selected : Finset X) (x : X) :
    parent selected (copy selected x) = x := by
  unfold copy
  split_ifs <;> rfl

@[simp] theorem copy_selected (selected : Finset X) (x : selected) :
    copy selected x.val = .inr x := dif_pos x.property

@[simp] theorem copy_other (selected : Finset X) {x : X} (hx : x ∉ selected) :
    copy selected x = .inl x := dif_neg hx

theorem copy_injective (selected : Finset X) : Function.Injective (copy selected) := by
  intro x y h
  have h' := congrArg (parent selected) h
  simpa only [parent_copy] using h'

def oldRead (selected : Finset X) (a : ∀ y, A (parent selected y)) : ∀ x, A x :=
  fun x => a (.inl x)

def copyRead (selected : Finset X) (a : ∀ y, A (parent selected y)) : ∀ x, A x :=
  Constraint.renameAssignment (parent selected) (copy selected) (parent_copy selected) a

@[simp] theorem copyRead_selected (selected : Finset X) (a : ∀ y, A (parent selected y))
    (x : selected) : copyRead selected a x.val = a (.inr x) := by
  change castValue (A := A) (congrArg (parent selected) (copy_selected selected x))
    (a (copy selected x.val)) = a (.inr x)
  rw [castValue_comp]
  exact castValue_assignment (copy_selected selected x) a

@[simp] theorem copyRead_other (selected : Finset X) (a : ∀ y, A (parent selected y))
    {x : X} (hx : x ∉ selected) : copyRead selected a x = a (.inl x) := by
  change castValue (A := A) (congrArg (parent selected) (copy_other selected hx))
    (a (copy selected x)) = a (.inl x)
  rw [castValue_comp]
  exact castValue_assignment (copy_other selected hx) a

def renameFor (selected : Finset X) (component : List (Fin m)) (j : Fin m) (x : X) :
    Variable selected := if j ∈ component then .inl x else copy selected x

@[simp] theorem parent_renameFor (selected : Finset X) (component : List (Fin m))
    (j : Fin m) (x : X) : parent selected (renameFor selected component j x) = x := by
  unfold renameFor
  split_ifs
  · rfl
  · exact parent_copy selected x

def originalConstraint (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (j : Fin m) :
    Constraint (Variable selected) (fun y => A (parent selected y)) :=
  (P.constraint j).renameVariables (parent selected) (renameFor selected component j)
    (parent_renameFor selected component j)

def coveredConstraint (P : System X A m) (selected : Finset X)
    (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i))) (j : Fin m) :
    Constraint (Variable selected) (fun y => A (parent selected y)) :=
  ((P.constraint j).withRelation (covers j)).renameVariables (parent selected)
    (copy selected) (parent_copy selected)

abbrev Link (selected : Finset X) := Σ x : selected, Set (A x.val × A x.val)

def linkConstraint (selected : Finset X) (link : Link (A := A) selected) :
    Constraint (Variable selected) (fun y => A (parent selected y)) where
  Index := Fin 2
  enumeration := inferInstance
  scope := ![Sum.inl link.1.val, Sum.inr link.1]
  relation := {t | (t 0, t 1) ∈ link.2}

def system (P : System X A m) (selected : Finset X) (component : List (Fin m))
    (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (links : List (Link (A := A) selected)) :
    System (Variable selected) (fun y => A (parent selected y))
      (m + component.length + links.length) where
  constraint := Fin.addCases
    (Fin.addCases (originalConstraint P selected component)
      (fun j => coveredConstraint P selected covers (component.get j)))
    (fun j => linkConstraint selected (links.get j))

@[simp] theorem system_original (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (links : List (Link (A := A) selected)) (j : Fin m) :
    (system P selected component covers links).constraint
        (Fin.castAdd links.length (Fin.castAdd component.length j)) =
      originalConstraint P selected component j := by
  simp only [system, Fin.addCases_left]

@[simp] theorem system_covered (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (links : List (Link (A := A) selected)) (j : Fin component.length) :
    (system P selected component covers links).constraint
        (Fin.castAdd links.length (Fin.natAdd m j)) =
      coveredConstraint P selected covers (component.get j) := by
  simp only [system, Fin.addCases_left, Fin.addCases_right]

@[simp] theorem system_link (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (links : List (Link (A := A) selected)) (j : Fin links.length) :
    (system P selected component covers links).constraint (Fin.natAdd (m + component.length) j) =
      linkConstraint selected (links.get j) := by
  simp only [system, Fin.addCases_right]

theorem originalConstraint_satisfies_iff (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (j : Fin m) (a : ∀ y, A (parent selected y)) :
    (originalConstraint P selected component j).Satisfies a ↔
      if j ∈ component then (P.constraint j).Satisfies (oldRead selected a)
      else (P.constraint j).Satisfies (copyRead selected a) := by
  rw [originalConstraint, Constraint.renamed_satisfies_iff]
  by_cases hj : j ∈ component
  · rw [if_pos hj]
    have heq : Constraint.renameAssignment (parent selected) (renameFor selected component j)
        (parent_renameFor selected component j) a = oldRead selected a := by
      funext x
      have hx : renameFor selected component j x = Sum.inl x := if_pos hj
      change castValue (A := A) (congrArg (parent selected) hx)
        (a (renameFor selected component j x)) = a (.inl x)
      rw [castValue_comp (parent selected) hx (a (renameFor selected component j x))]
      exact castValue_assignment hx a
    rw [heq]
  · rw [if_neg hj]
    have heq : Constraint.renameAssignment (parent selected) (renameFor selected component j)
        (parent_renameFor selected component j) a = copyRead selected a := by
      funext x
      have hx : renameFor selected component j x = copy selected x := if_neg hj
      change castValue (A := A) ((congrArg (parent selected) hx).trans (parent_copy selected x))
        (a (renameFor selected component j x)) = castValue (parent_copy selected x) (a (copy selected x))
      rw [castValue_trans (congrArg (parent selected) hx) (parent_copy selected x)
        (a (renameFor selected component j x)),
        castValue_comp (parent selected) hx (a (renameFor selected component j x))]
      exact congrArg (castValue (A := A) (parent_copy selected x)) (castValue_assignment hx a)
    rw [heq]

theorem system_solutions_iff (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (links : List (Link (A := A) selected)) (a : ∀ y, A (parent selected y)) :
    a ∈ (system P selected component covers links).Solutions ↔
      (∀ j, if j ∈ component then (P.constraint j).Satisfies (oldRead selected a)
        else (P.constraint j).Satisfies (copyRead selected a)) ∧
      (∀ j : Fin component.length,
        (fun i => copyRead selected a ((P.constraint (component.get j)).scope i)) ∈
          covers (component.get j)) ∧
      (∀ j : Fin links.length,
        (a (.inl (links.get j).1.val), a (.inr (links.get j).1)) ∈ (links.get j).2) := by
  constructor
  · intro ha
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h := ha (Fin.castAdd links.length (Fin.castAdd component.length j))
      rw [system_original, originalConstraint_satisfies_iff] at h
      exact h
    · intro j
      have h := ha (Fin.castAdd links.length (Fin.natAdd m j))
      rw [system_covered] at h
      exact h
    · intro j
      have h := ha (Fin.natAdd (m + component.length) j)
      rw [system_link] at h
      exact h
  · rintro ⟨horiginal, hcovered, hlinks⟩ j
    refine Fin.addCases ?_ ?_ j
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro r
        rw [system_original, originalConstraint_satisfies_iff]
        exact horiginal r
      · intro r
        rw [system_covered]
        exact hcovered r
    · intro r
      rw [system_link]
      exact hlinks r

theorem expandedCovering (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (links : List (Link (A := A) selected))
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (hcover : ∀ j ∈ component, (P.constraint j).relation ⊆ covers j)
    (href : ∀ j : Fin links.length, ∀ a : A (links.get j).1.val, (a, a) ∈ (links.get j).2) :
    ExpandedCovering P (parent selected) (system P selected component covers links) := by
  constructor
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro r
      rw [system_original]
      refine Or.inl ⟨?_, r, ?_⟩
      · rw [originalConstraint, Constraint.renamed_parent_scope_eq]
        exact hinj r
      · exact (P.constraint r).renamed_parent_weakerEquivalent
          (parent selected) (renameFor selected component r) (parent_renameFor selected component r)
    · intro r
      rw [system_covered]
      refine Or.inl ⟨?_, component.get r, ?_⟩
      · rw [coveredConstraint, Constraint.renamed_parent_scope_eq]
        exact hinj (component.get r)
      · apply Constraint.WeakerOrEquivalent.trans
          (((P.constraint (component.get r)).withRelation (covers (component.get r))).renamed_parent_weakerEquivalent
            (parent selected) (copy selected) (parent_copy selected))
        exact ⟨Set.Subset.refl _, fun _ ha => hcover (component.get r) (List.get_mem _ _) ha⟩
  · intro r
    rw [system_link]
    refine Or.inr ⟨?_, ?_⟩
    · intro i i'
      change Fin 2 at i i'
      fin_cases i <;> fin_cases i' <;> rfl
    · intro a
      exact href r (a (links.get r).1.val)

omit [DecidableEq X] in
theorem linkConstraint_compatible (selected : Finset X) (link : Link (A := A) selected)
    (w : ∀ x, (Fin k → A x) → A x)
    (hlink : CompatibleRelation (w link.1.val) (w link.1.val) link.2) :
    (linkConstraint selected link).Compatible (fun y => w (parent selected y)) := by
  intro rows hrows
  exact hlink (fun r => rows r (0 : Fin 2)) (fun r => rows r (1 : Fin 2)) hrows

theorem system_compatible (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (links : List (Link (A := A) selected)) (w : ∀ x, (Fin k → A x) → A x)
    (hP : ∀ j, (P.constraint j).Compatible w)
    (hcover : ∀ j ∈ component,
      IsSubuniverse (Relations.productOperation (fun i => w ((P.constraint j).scope i))) (covers j))
    (hlinks : ∀ j : Fin links.length, CompatibleRelation
      (w (links.get j).1.val) (w (links.get j).1.val) (links.get j).2) :
    ∀ j, ((system P selected component covers links).constraint j).Compatible
      (fun y => w (parent selected y)) := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro r
      rw [system_original]
      exact (P.constraint r).renamed_compatible (parent selected)
        (renameFor selected component r) (parent_renameFor selected component r) w (hP r)
    · intro r
      rw [system_covered]
      exact ((P.constraint (component.get r)).withRelation (covers (component.get r))).renamed_compatible
        (parent selected) (copy selected) (parent_copy selected) w
        (hcover (component.get r) (List.get_mem _ _))
  · intro r
    rw [system_link]
    exact linkConstraint_compatible selected (links.get r) w (hlinks r)

omit [DecidableEq X] in
@[simp] theorem oldRead_pullback (selected : Finset X) (a : ∀ x, A x) :
    oldRead selected (fun y => a (parent selected y)) = a := rfl

@[simp] theorem copyRead_pullback (selected : Finset X) (a : ∀ x, A x) :
    copyRead selected (fun y => a (parent selected y)) = a := by
  funext x
  exact castValue_assignment (parent_copy selected x) a

theorem solution_pullback (P : System X A m) (selected : Finset X)
    (component : List (Fin m)) (covers : ∀ j, Set (∀ i, A ((P.constraint j).scope i)))
    (links : List (Link (A := A) selected))
    (hcover : ∀ j ∈ component, (P.constraint j).relation ⊆ covers j)
    (href : ∀ j : Fin links.length, ∀ a : A (links.get j).1.val, (a, a) ∈ (links.get j).2)
    {a : ∀ x, A x} (ha : a ∈ P.Solutions) :
    (fun y => a (parent selected y)) ∈ (system P selected component covers links).Solutions := by
  apply (system_solutions_iff P selected component covers links _).mpr
  simp only [oldRead_pullback, copyRead_pullback]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    split_ifs <;> exact ha j
  · intro j
    exact hcover (component.get j) (List.get_mem _ _) (ha (component.get j))
  · intro j
    exact href j (a (links.get j).1.val)

end ImpDichotomy.CSP.Heterogeneous.ComponentCopy
