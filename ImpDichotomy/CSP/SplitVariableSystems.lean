import ImpDichotomy.CSP.HeterogeneousRenaming

/-!
# Actual split-variable systems with added binary constraints

One original variable is replaced by two fresh indexed names; every other
variable retains an independent original name.  Each original constraint
chooses one of the two copies, and concrete binary tables are appended on
the split pair.  The complete finite system, typed tables, compatibility
and expanded-covering property are constructed, including nullaries and
unused variables.  This is the concrete system-construction layer of the
source transformation T2, independent of its later unsatisfiability proof.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]

namespace SplitVariable

abbrev Variable (selected : X) := Fin 2 ⊕ {x : X // x ≠ selected}

def parent (selected : X) : Variable selected → X
  | .inl _ => selected
  | .inr x => x.val

def rename (selected : X) (side : Fin 2) (x : X) : Variable selected :=
  if hx : x = selected then .inl side else .inr ⟨x, hx⟩

@[simp] theorem parent_rename (selected : X) (side : Fin 2) (x : X) :
    parent selected (rename selected side x) = x := by
  unfold rename
  split_ifs with hx
  · exact hx.symm
  · rfl

@[simp] theorem rename_selected (selected : X) (side : Fin 2) :
    rename selected side selected = .inl side := dif_pos rfl

@[simp] theorem rename_other (selected : X) (side : Fin 2) {x : X} (h : x ≠ selected) :
    rename selected side x = .inr ⟨x, h⟩ := dif_neg h

def renamedConstraint (P : System X A m) (selected : X) (side : Fin m → Fin 2) (j : Fin m) :
    Constraint (Variable selected) (fun y => A (parent selected y)) :=
  (P.constraint j).renameVariables (parent selected) (rename selected (side j)) (parent_rename selected (side j))

def pairConstraint (selected : X) (R : Set (A selected × A selected)) :
    Constraint (Variable selected) (fun y => A (parent selected y)) where
  Index := Fin 2
  enumeration := inferInstance
  scope := Sum.inl
  relation := {t | (t 0, t 1) ∈ R}

/-- Original constraints keep their original finite indices in the left
summand; every supplied binary table gets one actual appended constraint. -/
def system (P : System X A m) (selected : X) (side : Fin m → Fin 2)
    (pairs : List (Set (A selected × A selected))) :
    System (Variable selected) (fun y => A (parent selected y)) (m + pairs.length) where
  constraint := Fin.addCases (renamedConstraint P selected side)
    (fun j => pairConstraint selected (pairs.get j))

@[simp] theorem system_constraint_original (P : System X A m) (selected : X) (side : Fin m → Fin 2)
    (pairs : List (Set (A selected × A selected))) (j : Fin m) :
    (system P selected side pairs).constraint (Fin.castAdd pairs.length j) =
      renamedConstraint P selected side j := by
  simp only [system, Fin.addCases_left]

@[simp] theorem system_constraint_pair (P : System X A m) (selected : X) (side : Fin m → Fin 2)
    (pairs : List (Set (A selected × A selected))) (j : Fin pairs.length) :
    (system P selected side pairs).constraint (Fin.natAdd m j) =
      pairConstraint selected (pairs.get j) := by
  simp only [system, Fin.addCases_right]

/-- The source T2 tables are reflexive congruences or reflexive stable
covers.  Reflexivity suffices to verify their expanded-cover branch. -/
theorem expandedCovering (P : System X A m) (selected : X) (side : Fin m → Fin 2)
    (pairs : List (Set (A selected × A selected)))
    (hinj : ∀ j : Fin m, Function.Injective (P.constraint j).scope)
    (href : ∀ j : Fin pairs.length, ∀ a : A selected, (a, a) ∈ pairs.get j) :
    ExpandedCovering P (parent selected) (system P selected side pairs) := by
  constructor
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro r
    rw [system_constraint_original]
    refine Or.inl ⟨?_, r, ?_⟩
    · rw [renamedConstraint, Constraint.renamed_parent_scope_eq]
      exact hinj r
    · exact (P.constraint r).renamed_parent_weakerEquivalent (parent selected)
        (rename selected (side r)) (parent_rename selected (side r))
  · intro r
    rw [system_constraint_pair]
    refine Or.inr ⟨fun _ _ => rfl, ?_⟩
    intro a
    exact href r (a selected)

omit [DecidableEq X] in
theorem pairConstraint_compatible (selected : X) (w : ∀ x, (Fin k → A x) → A x)
    {R : Set (A selected × A selected)} (hR : CompatibleRelation (w selected) (w selected) R) :
    (pairConstraint selected R).Compatible (fun y => w (parent selected y)) := by
  intro a ha
  exact hR (fun q => a q (0 : Fin 2)) (fun q => a q (1 : Fin 2)) ha

/-- Every new relation is verified under the original inherited operation;
there is no supplied preservation premise about the assembled system. -/
theorem compatible (P : System X A m) (selected : X) (side : Fin m → Fin 2)
    (pairs : List (Set (A selected × A selected))) (w : ∀ x, (Fin k → A x) → A x)
    (hP : ∀ j, (P.constraint j).Compatible w)
    (hpairs : ∀ j : Fin pairs.length, CompatibleRelation (w selected) (w selected) (pairs.get j)) :
    ∀ j, ((system P selected side pairs).constraint j).Compatible (fun y => w (parent selected y)) := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro r
    rw [system_constraint_original]
    exact (P.constraint r).renamed_compatible (parent selected) (rename selected (side r))
      (parent_rename selected (side r)) w (hP r)
  · intro r
    rw [system_constraint_pair]
    exact pairConstraint_compatible selected w (hpairs r)

end SplitVariable
end ImpDichotomy.CSP.Heterogeneous
