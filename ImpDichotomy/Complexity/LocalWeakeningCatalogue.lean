import ImpDichotomy.Complexity.MachineRelationPalette
import ImpDichotomy.CSP.FiniteAllWeakenings

/-!
# Fixed bounded-arity catalogues of literal compatible local weakenings

Current local domains are part of the finite key. Compatibility and
no-dummy tests therefore use the actual restricted heterogeneous algebra,
not the ambient operation on an incorrectly enlarged carrier. Canonical
tables contain only tuples in those current domains. The catalogue is
fixed once the finite carrier, arity bound and operation are fixed.
-/

namespace ImpDichotomy.Complexity.LocalWeakeningCatalogue

open Algebra CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {R m : ℕ}

abbrev Data (D : Type) (R : ℕ) :=
  (arity : Fin (R+1)) × ((Fin arity.val→Finset D) × Finset (Fin arity.val→D))

abbrev Recipe (D : Type) (arity : ℕ) :=
  (scope : Finset (Fin arity)) × Finset (scope→D)

def source (data : Data D R) :
    CSP.Heterogeneous.Constraint (Fin data.1.val) (fun i => (data.2.1 i : Set D)) where
  Index := Fin data.1.val
  enumeration := inferInstance
  scope := id
  relation := {row | (fun i => (row i).val)∈data.2.2}

def constraint (data : Data D R) (recipe : Recipe D data.1.val) :
    CSP.Heterogeneous.Constraint (Fin data.1.val) (fun i => (data.2.1 i : Set D)) :=
  CSP.Heterogeneous.Constraint.onVariables recipe.1 {row | (fun i => (row i).val)∈recipe.2}

instance constraint_index_decidableEq (data : Data D R) (recipe : Recipe D data.1.val) :
    DecidableEq (constraint data recipe).Index := inferInstanceAs (DecidableEq recipe.1)

def Canonical (data : Data D R) (recipe : Recipe D data.1.val) : Prop :=
  ∀row∈recipe.2,∀i,row i∈data.2.1 i.val

def IsWeakening (w : (Fin m→D)→D) (data : Data D R) (recipe : Recipe D data.1.val) : Prop :=
  Canonical data recipe ∧
  ∃hclosed : ∀i,IsSubuniverse w (data.2.1 i : Set D),
    (constraint data recipe).Compatible (fun i => restrictedOperation (hclosed i)) ∧
    CSP.Relations.NoDummy (constraint data recipe).relation ∧
    (constraint data recipe).WeakerOrEquivalent (source data)

def IsStrictWeakening (w : (Fin m→D)→D) (data : Data D R) (recipe : Recipe D data.1.val) : Prop :=
  IsWeakening w data recipe ∧ (constraint data recipe).WeakerThan (source data)

noncomputable def all (w : (Fin m→D)→D) (data : Data D R) : List (Recipe D data.1.val) := by
  classical
  exact (Finset.univ : Finset (Recipe D data.1.val)).toList.filter (fun recipe => decide (IsWeakening w data recipe))

noncomputable def strict (w : (Fin m→D)→D) (data : Data D R) : List (Recipe D data.1.val) := by
  classical
  exact (Finset.univ : Finset (Recipe D data.1.val)).toList.filter (fun recipe => decide (IsStrictWeakening w data recipe))

theorem mem_all_iff (w : (Fin m→D)→D) (data : Data D R) (recipe : Recipe D data.1.val) :
    recipe∈all w data ↔ IsWeakening w data recipe := by
  classical
  simp only [all,List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and,decide_eq_true_eq]

theorem mem_strict_iff (w : (Fin m→D)→D) (data : Data D R) (recipe : Recipe D data.1.val) :
    recipe∈strict w data ↔ IsStrictWeakening w data recipe := by
  classical
  simp only [strict,List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and,decide_eq_true_eq]

noncomputable def erase (recipe : Recipe D m) : ScopedTableMachine.ConstraintData (D := D) :=
  ScopedTableMachine.eraseConstraint ⟨recipe.1,recipe.2⟩

noncomputable def write (w : (Fin m→D)→D) (data : Data D R) :
    List (ScopedTableMachine.ConstraintData (D := D)) := (all w data).map erase

noncomputable def writeStrict (w : (Fin m→D)→D) (data : Data D R) :
    List (ScopedTableMachine.ConstraintData (D := D)) := (strict w data).map erase

theorem write_spec (w : (Fin m→D)→D) (data : Data D R) (raw : ScopedTableMachine.ConstraintData (D := D)) :
    raw∈write w data ↔ ∃recipe,IsWeakening w data recipe ∧ erase recipe=raw := by
  simp only [write,List.mem_map,mem_all_iff]

theorem writeStrict_spec (w : (Fin m→D)→D) (data : Data D R) (raw : ScopedTableMachine.ConstraintData (D := D)) :
    raw∈writeStrict w data ↔ ∃recipe,IsStrictWeakening w data recipe ∧ erase recipe=raw := by
  simp only [writeStrict,List.mem_map,mem_strict_iff]

def fallback : Data D R := ⟨⟨0,by omega⟩,(Fin.elim0,∅)⟩

end ImpDichotomy.Complexity.LocalWeakeningCatalogue
