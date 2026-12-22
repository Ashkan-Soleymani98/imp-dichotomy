import ImpDichotomy.CSP.ComponentOutsideRecords
import ImpDichotomy.CSP.ParentPairConstraints
import ImpDichotomy.CSP.ConstraintListSystems

/-!
# The literal double-copy auxiliary instance in Zhuk 9.13, Case 2

There are two fresh names per MinVar and one actual auxiliary name for
each outside congruence record.  Original component constraints stay on
old names, outside constraints use double-prime names, and a primed
component copy has the explicitly supplied current tables.  The three
families of outside-congruence links and the generated optimal links are
all actual typed constraints.  Initial/final tables are defined literally.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

abbrev Variable (root : Fin m) :=
  X ⊕ ((Fin 2 × F.componentMinVariables root) ⊕ Fin (F.outsideRecords root).length)

noncomputable def parent (root : Fin m) : Variable F root → X
  | .inl x => x
  | .inr (.inl sx) => sx.2.val
  | .inr (.inr j) => ((F.outsideRecords root).get j).1.val

noncomputable def rename (root : Fin m) (side : Fin 2) (x : X) : Variable F root :=
  if hx : x ∈ F.componentMinVariables root then .inr (.inl (side, ⟨x, hx⟩)) else .inl x

omit [DecidableEq X] in
@[simp] theorem parent_old (root : Fin m) (x : X) : parent F root (.inl x) = x := rfl

@[simp] theorem parent_rename (root : Fin m) (side : Fin 2) (x : X) :
    parent F root (rename F root side x) = x := by
  unfold rename
  split_ifs <;> rfl

@[simp] theorem rename_selected (root : Fin m) (side : Fin 2) (x : F.componentMinVariables root) :
    rename F root side x.val = .inr (.inl (side, x)) := dif_pos x.property

@[simp] theorem rename_other (root : Fin m) (side : Fin 2) {x : X} (hx : x ∉ F.componentMinVariables root) :
    rename F root side x = .inl x := dif_neg hx

noncomputable def oldRead (root : Fin m) (a : ∀ z, A (parent F root z)) : ∀ x, A x :=
  fun x => a (.inl x)

noncomputable def read (root : Fin m) (side : Fin 2) (a : ∀ z, A (parent F root z)) : ∀ x, A x :=
  Constraint.renameAssignment (parent F root) (rename F root side) (parent_rename F root side) a

@[simp] theorem read_selected (root : Fin m) (side : Fin 2) (a : ∀ z, A (parent F root z))
    (x : F.componentMinVariables root) : read F root side a x.val = a (.inr (.inl (side, x))) := by
  change castValue (A := A) (congrArg (parent F root) (rename_selected F root side x))
    (a (rename F root side x.val)) = a (.inr (.inl (side, x)))
  rw [castValue_comp]
  exact castValue_assignment (rename_selected F root side x) a

@[simp] theorem read_other (root : Fin m) (side : Fin 2) (a : ∀ z, A (parent F root z))
    {x : X} (hx : x ∉ F.componentMinVariables root) : read F root side a x = a (.inl x) := by
  change castValue (A := A) (congrArg (parent F root) (rename_other F root side hx))
    (a (rename F root side x)) = a (.inl x)
  rw [castValue_comp]
  exact castValue_assignment (rename_other F root side hx) a

noncomputable def renameFor (root : Fin m) (j : Fin m) (x : X) : Variable F root :=
  if j ∈ F.componentList root then .inl x else rename F root 1 x

@[simp] theorem parent_renameFor (root : Fin m) (j : Fin m) (x : X) :
    parent F root (renameFor F root j x) = x := by
  unfold renameFor
  split_ifs
  · rfl
  · exact parent_rename F root 1 x

noncomputable def originalConstraint (root : Fin m) (j : Fin m) :
    Constraint (Variable F root) (fun z => A (parent F root z)) :=
  (P.constraint j).renameVariables (parent F root) (renameFor F root j) (parent_renameFor F root j)

abbrev Tables (root : Fin m) := ∀ j : Fin (F.componentList root).length,
  Set (∀ i, A ((P.constraint ((F.componentList root).get j)).scope i))

noncomputable def initialTables (root : Fin m) : Tables F root :=
  fun j => (P.constraint ((F.componentList root).get j)).relation

noncomputable def finalTables (root : Fin m) : Tables F root :=
  fun j => F.constraintCover ((F.componentList root).get j)

noncomputable def copiedConstraint (root : Fin m) (tables : Tables F root)
    (j : Fin (F.componentList root).length) :
    Constraint (Variable F root) (fun z => A (parent F root z)) :=
  ((P.constraint ((F.componentList root).get j)).withRelation (tables j)).renameVariables
    (parent F root) (rename F root 0) (parent_rename F root 0)

noncomputable def couplingConstraint (root : Fin m) (side : Fin 2)
    (j : Fin (F.outsideRecords root).length) :
    Constraint (Variable F root) (fun z => A (parent F root z)) :=
  parentPairConstraint (parent F root) ((F.outsideRecords root).get j).1.val
    (rename F root side ((F.outsideRecords root).get j).1.val) (.inr (.inr j))
    (parent_rename F root side _) rfl (congruencePairs ((F.outsideRecords root).get j).2)

noncomputable def coverConstraint (root : Fin m) (j : Fin (F.outsideRecords root).length) :
    Constraint (Variable F root) (fun z => A (parent F root z)) :=
  parentPairConstraint (parent F root) ((F.outsideRecords root).get j).1.val
    (.inl ((F.outsideRecords root).get j).1.val)
    (rename F root 1 ((F.outsideRecords root).get j).1.val)
    rfl (parent_rename F root 1 _) (chosenStableCover (F.outsideRecords_irreducible root j))

noncomputable def optimalConstraint (root : Fin m)
    (entry : ComponentCopy.Link (A := A) (F.componentMinVariables root)) :
    Constraint (Variable F root) (fun z => A (parent F root z)) :=
  parentPairConstraint (parent F root) entry.1.val (.inl entry.1.val)
    (rename F root 0 entry.1.val) rfl (parent_rename F root 0 _) entry.2

noncomputable def constraints (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) : List (Constraint (Variable F root) (fun z => A (parent F root z))) :=
  List.ofFn (originalConstraint F root) ++ List.ofFn (copiedConstraint F root tables) ++
    List.ofFn (couplingConstraint F root 0) ++ List.ofFn (couplingConstraint F root 1) ++
    List.ofFn (coverConstraint F root) ++
    (F.componentOptimalLinks root hk hcycle).map (optimalConstraint F root)

noncomputable def system (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) := ConstraintList.system (constraints F root hk hcycle tables)

theorem constraints_length (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (tables : Tables F root) :
    (constraints F root hk hcycle tables).length =
      m + (F.componentList root).length + 3 * (F.outsideRecords root).length +
        (F.componentOptimalLinks root hk hcycle).length := by
  simp only [constraints, List.length_append, List.length_ofFn, List.length_map]
  omega

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
