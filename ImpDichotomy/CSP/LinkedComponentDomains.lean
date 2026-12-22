import ImpDichotomy.CSP.HeterogeneousPathAlgebras
import ImpDichotomy.CSP.CrucialOccurrences

/-!
# Actual linked components as closed domain restrictions

The fixed endpoint is an actual value in an actual variable. Composition
and reversal use the literal constraint paths. The component domains are
subuniverses by finite cycle consistency and idempotence, including paths
through repeated scope variables.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m r : ℕ}

theorem System.linkedPairs_refl (P : System X A m) (x : X) (a : A x) :
    (a, a) ∈ P.LinkedPairs x x := ⟨.nil x, rfl⟩

theorem System.linkedPairs_symm {P : System X A m} {x y : X} {a : A x} {b : A y}
    (h : (a, b) ∈ P.LinkedPairs x y) : (b, a) ∈ P.LinkedPairs y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, (p.supports_reverse_iff a b).mpr hp⟩

theorem System.linkedPairs_trans {P : System X A m} {x y z : X}
    {a : A x} {b : A y} {c : A z}
    (hab : (a, b) ∈ P.LinkedPairs x y) (hbc : (b, c) ∈ P.LinkedPairs y z) :
    (a, c) ∈ P.LinkedPairs x z := by
  obtain ⟨p, hp⟩ := hab
  obtain ⟨q, hq⟩ := hbc
  exact ⟨p.append q, b, hp, hq⟩

def System.linkedDomain (P : System X A m) (x : X) (c : A x) (y : X) : Set (A y) :=
  {b | (c, b) ∈ P.LinkedPairs x y}

theorem System.linkedDomain_closed {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) (hw : ∀ x, IsIdempotent (w x))
    (x : X) (c : A x) (y : X) [Finite (A x)] [Finite (A y)] :
    IsSubuniverse (w y) (P.linkedDomain x c y) := by
  intro a ha
  have h := P.linkedPairs_compatible hP hr hcycle (fun _ => c) a ha
  simpa only [hw x c] using h

theorem System.mem_linkedDomain_self (P : System X A m) (x : X) (c : A x) :
    c ∈ P.linkedDomain x c x := P.linkedPairs_refl x c

theorem System.linkedDomain_eq_of_linked {P : System X A m} {x y : X} {c : A x} {d : A y}
    (hcd : (c, d) ∈ P.LinkedPairs x y) (z : X) : P.linkedDomain x c z = P.linkedDomain y d z := by
  ext e
  constructor
  · exact fun h => P.linkedPairs_trans (P.linkedPairs_symm hcd) h
  · exact fun h => P.linkedPairs_trans hcd h

theorem ConstraintPath.supports_solution {P : System X A m} {a : ∀ x, A x}
    (ha : a ∈ P.Solutions) {x y : X} (path : ConstraintPath P x y) : path.Supports (a x) (a y) := by
  induction path with
  | nil => rfl
  | transport h => cases h; rfl
  | step j i i' =>
      refine ⟨fun q => a ((P.constraint j).scope q), ha j, ?_, rfl, rfl⟩
      intro q q' h
      exact castValue_assignment h a
  | append p q ihp ihq => exact ⟨_, ihp, ihq⟩

theorem System.solution_mem_linkedDomain {P : System X A m} {a : ∀ x, A x}
    (ha : a ∈ P.Solutions) {x y : X} (path : ConstraintPath P x y) :
    a y ∈ P.linkedDomain x (a x) y := ⟨path, path.supports_solution ha⟩

end ImpDichotomy.CSP.Heterogeneous
