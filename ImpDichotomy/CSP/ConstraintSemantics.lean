import ImpDichotomy.CSP.CoordinateLinkedPaths

/-!
# Native heterogeneous constraint implication and parent maps

Weakening compares both the actual occurring variables and satisfaction
on typed assignments.  Parent maps retain the original finite argument
index type and the actual relation table.  Compatibility and solution
pullback are proved directly, including nullary constraints and unused
variables.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X Y : Type} {A : X → Type} {k : ℕ}

namespace Constraint

def scopeVariables (c : Constraint X A) : Set X := Set.range c.scope

def predicate (c : Constraint X A) : Set (∀ x, A x) := {a | c.Satisfies a}

def Compatible (c : Constraint X A) (w : ∀ x, (Fin k → A x) → A x) : Prop :=
  IsSubuniverse (Relations.productOperation (fun i => w (c.scope i))) c.relation

theorem predicate_closed {c : Constraint X A} {w : ∀ x, (Fin k → A x) → A x}
    (hc : c.Compatible w) : IsSubuniverse (Relations.productOperation w) c.predicate := by
  intro a ha
  exact hc (fun q i => a q (c.scope i)) ha

/-- The scope condition is the first clause of source Section 3.6; the
implication is its second clause on actual typed assignments. -/
def WeakerOrEquivalent (c d : Constraint X A) : Prop :=
  c.scopeVariables ⊆ d.scopeVariables ∧ d.predicate ⊆ c.predicate

def WeakerThan (c d : Constraint X A) : Prop :=
  c.WeakerOrEquivalent d ∧ ¬c.predicate ⊆ d.predicate

def SemanticallyEquivalent (c d : Constraint X A) : Prop := c.predicate = d.predicate

theorem WeakerOrEquivalent.refl (c : Constraint X A) : c.WeakerOrEquivalent c :=
  ⟨Set.Subset.refl _, Set.Subset.refl _⟩

theorem WeakerOrEquivalent.trans {b c d : Constraint X A}
    (hbc : b.WeakerOrEquivalent c) (hcd : c.WeakerOrEquivalent d) : b.WeakerOrEquivalent d :=
  ⟨hbc.1.trans hcd.1, hcd.2.trans hbc.2⟩

/-- Rename every variable to its actual parent, preserving argument
positions and tables definitionally. -/
def pushForward (parent : Y → X) (c : Constraint Y (fun y => A (parent y))) : Constraint X A where
  Index := c.Index
  enumeration := c.enumeration
  scope := fun i => parent (c.scope i)
  relation := c.relation

@[simp] theorem pushForward_satisfies (parent : Y → X)
    (c : Constraint Y (fun y => A (parent y))) (a : ∀ x, A x) :
    (c.pushForward parent).Satisfies a ↔ c.Satisfies (fun y => a (parent y)) := Iff.rfl

theorem pushForward_compatible (parent : Y → X)
    (c : Constraint Y (fun y => A (parent y)))
    (w : ∀ x, (Fin k → A x) → A x)
    (hc : c.Compatible (fun y => w (parent y))) : (c.pushForward parent).Compatible w := hc

end Constraint

/-- A native finite expanded covering, with the exact two alternatives of
source 6.3: a distinct-parent weakening, or an actual reflexive table on a
single parent.  The agreement of shared names is carried separately when
variable types overlap; here the parent map itself is explicit. -/
structure ExpandedCovering {m l : ℕ} (P : System X A m) (parent : Y → X)
    (Q : System Y (fun y => A (parent y)) l) : Prop where
  constraint : ∀ j : Fin l,
    (Function.Injective (Q.constraint j |>.pushForward parent |>.scope) ∧
      ∃ r : Fin m, (Q.constraint j |>.pushForward parent).WeakerOrEquivalent (P.constraint r)) ∨
    ((∀ i i' : (Q.constraint j).Index, parent ((Q.constraint j).scope i) = parent ((Q.constraint j).scope i')) ∧
      ∀ a : ∀ x, A x, (Q.constraint j |>.pushForward parent).Satisfies a)

/-- Original solutions expand by the actual parent map. -/
theorem ExpandedCovering.solution_pullback {m l : ℕ} {P : System X A m}
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}
    (hQ : ExpandedCovering P parent Q) {a : ∀ x, A x} (ha : a ∈ P.Solutions) :
    (fun y => a (parent y)) ∈ Q.Solutions := by
  intro j
  rcases hQ.constraint j with ⟨_, r, hweak⟩ | ⟨_, href⟩
  · exact hweak.2 (ha r)
  · exact href a

/-- Push-forward keeps every individual constraint, including false
nullaries.  It merely identifies variable names using the actual map. -/
def System.pushForward {l : ℕ} (parent : Y → X)
    (Q : System Y (fun y => A (parent y)) l) : System X A l where
  constraint := fun j => (Q.constraint j).pushForward parent

@[simp] theorem System.pushForward_solution_iff {l : ℕ} (parent : Y → X)
    (Q : System Y (fun y => A (parent y)) l) (a : ∀ x, A x) :
    a ∈ (Q.pushForward parent).Solutions ↔ (fun y => a (parent y)) ∈ Q.Solutions := Iff.rfl

end ImpDichotomy.CSP.Heterogeneous
