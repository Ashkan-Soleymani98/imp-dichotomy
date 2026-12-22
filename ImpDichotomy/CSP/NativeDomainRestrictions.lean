import ImpDichotomy.CSP.LinkedComponentDomains

/-!
# Literal domain restrictions of native heterogeneous systems

All argument indices and variable scopes remain the actual originals.
The restricted table consists exactly of original rows whose values have
the specified domain subtype. Repeated variables and nullary constraints
retain their original semantics.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m r : ℕ}

def Constraint.restrictDomains (c : Constraint X A) (D : ∀ x, Set (A x)) :
    Constraint X (fun x => D x) where
  Index := c.Index
  enumeration := c.enumeration
  scope := c.scope
  relation := {a | (fun i => (a i).val) ∈ c.relation}

def System.restrictDomains (P : System X A m) (D : ∀ x, Set (A x)) :
    System X (fun x => D x) m := ⟨fun j => (P.constraint j).restrictDomains D⟩

instance restrictDomains_indexDecidableEq (P : System X A m)
    [∀ j, DecidableEq (P.constraint j).Index] (D : ∀ x, Set (A x)) (j : Fin m) :
    DecidableEq ((P.restrictDomains D).constraint j).Index := inferInstanceAs
      (DecidableEq (P.constraint j).Index)

theorem System.restrictDomains_solution_iff (P : System X A m) (D : ∀ x, Set (A x))
    (a : ∀ x, D x) :
    a ∈ (P.restrictDomains D).Solutions ↔ (fun x => (a x).val) ∈ P.Solutions := Iff.rfl

theorem System.restrictDomains_solutions_nonempty_iff (P : System X A m) (D : ∀ x, Set (A x)) :
    (P.restrictDomains D).Solutions.Nonempty ↔ (P.restrictedSolutions D).Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun x => (a x).val, ha, fun x => (a x).property⟩
  · rintro ⟨a, ha, haD⟩
    exact ⟨fun x => ⟨a x, haD x⟩, ha⟩

theorem System.restrictDomains_preserved {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w)
    {D : ∀ x, Set (A x)} (hD : ∀ x, IsSubuniverse (w x) (D x)) :
    (P.restrictDomains D).PreservedBy (fun x => restrictedOperation (hD x)) := by
  intro j a ha
  exact hP j (fun q i => (a q i).val) ha

/-- Each value in each specified current domain has an actual coherent
constraint row in the current domains. Nullary feasibility is separate. -/
def System.IsOneConsistentOn (P : System X A m) (D : ∀ x, Set (A x)) : Prop :=
  ∀ j : Fin m, ∀ i : (P.constraint j).Index, ∀ a ∈ D ((P.constraint j).scope i),
    ∃ t ∈ (P.constraint j).relation, (P.constraint j).CoherentTuple t ∧
      (∀ q, t q ∈ D ((P.constraint j).scope q)) ∧ t i = a

end ImpDichotomy.CSP.Heterogeneous
