import ImpDichotomy.CSP.ConstraintNormalization
import ImpDichotomy.CSP.CrucialRelationFamilies

/-!
# Finite physical-scope tables and the actual weakening predicate family

The table carrier is a subtype of its displayed finite physical scope.
Thus its argument indices, scope injectivity and equality decisions remain
explicit.  The candidate family consists exactly of compatible no-dummy
normalized constraints weaker or equivalent to an original constraint.
Every compatible primitive weakening has a normalized candidate with the
same actual predicate, including repeated scopes and nullaries.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {m n k : ℕ} [Fintype X] [DecidableEq X]

structure NormalizedTable (X : Type) (A : X → Type) where
  scope : Finset X
  relation : Set (∀ x : scope, A x.val)

def NormalizedTable.constraint (c : NormalizedTable X A) : Constraint X A :=
  Constraint.onVariables c.scope c.relation

structure NormalizedSystem (X : Type) (A : X → Type) (n : ℕ) where
  table : Fin n → NormalizedTable X A

def NormalizedSystem.system (Q : NormalizedSystem X A n) : System X A n where
  constraint := fun j => (Q.table j).constraint

instance normalizedSystem_indexDecidableEq (Q : NormalizedSystem X A n) (j : Fin n) :
    DecidableEq (Q.system.constraint j).Index := inferInstanceAs (DecidableEq (Q.table j).scope)

omit [Fintype X] [DecidableEq X] in
theorem NormalizedSystem.scope_injective (Q : NormalizedSystem X A n) (j : Fin n) :
    Function.Injective (Q.system.constraint j).scope := Subtype.val_injective

def NormalizedTable.WeakFor (P : System X A m) (w : ∀ x, (Fin k → A x) → A x)
    (c : NormalizedTable X A) : Prop :=
  IsSubuniverse (productOperation (fun x : c.scope => w x.val)) c.relation ∧
    NoDummy c.relation ∧ ∃ j : Fin m, c.constraint.WeakerOrEquivalent (P.constraint j)

def System.weakPredicates (P : System X A m) (w : ∀ x, (Fin k → A x) → A x) :
    Set (Set (∀ x, A x)) :=
  {R | ∃ c : NormalizedTable X A, c.WeakFor P w ∧ c.constraint.predicate = R}

theorem System.compatible_weakening_mem_weakPredicates (P : System X A m)
    (w : ∀ x, (Fin k → A x) → A x) (c : Constraint X A)
    (hc : c.Compatible w) (j : Fin m) (hweak : c.WeakerOrEquivalent (P.constraint j)) :
    c.predicate ∈ P.weakPredicates w := by
  obtain ⟨S, R, hclosed, hno, hnormweak, hnormeq⟩ := c.exists_normalized w hc
  exact ⟨⟨S, R⟩, ⟨hclosed, hno, j, hnormweak.trans hweak⟩, hnormeq⟩

theorem System.original_mem_weakPredicates (P : System X A m)
    (w : ∀ x, (Fin k → A x) → A x) (hP : ∀ j, (P.constraint j).Compatible w) (j : Fin m) :
    (P.constraint j).predicate ∈ P.weakPredicates w :=
  P.compatible_weakening_mem_weakPredicates w (P.constraint j) (hP j) j
    (Constraint.WeakerOrEquivalent.refl _)

theorem System.weakPredicates_holds_iff (P : System X A m)
    (w : ∀ x, (Fin k → A x) → A x) (hP : ∀ j, (P.constraint j).Compatible w) (a : ∀ x, A x) :
    FamilyHolds (P.weakPredicates w) a ↔ a ∈ P.Solutions := by
  constructor
  · intro ha j
    exact ha _ (P.original_mem_weakPredicates w hP j)
  · intro ha R ⟨c, ⟨_, _, j, hweak⟩, heq⟩
    exact (Eq.to_iff (congrArg (fun S => a ∈ S) heq)).mp (hweak.2 (ha j))

end ImpDichotomy.CSP.Heterogeneous
