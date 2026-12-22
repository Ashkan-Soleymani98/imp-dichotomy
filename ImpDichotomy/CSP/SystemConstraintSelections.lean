import ImpDichotomy.CSP.ConnectedPrimeExtensions
import ImpDichotomy.CSP.CrucialInstances

/-!
# Literal constraint selections in native heterogeneous systems

A selected subsystem keeps the actual constraint data and all variable
carriers. No tuple, coordinate, relation, or path is replaced by an
abstract interpretation. Repeated selections are allowed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m l r : ℕ}

def System.selectConstraints (P : System X A m) (indices : Fin l → Fin m) : System X A l :=
  ⟨fun j => P.constraint (indices j)⟩

instance selectConstraints_indexDecidableEq (P : System X A m)
    [∀ j, DecidableEq (P.constraint j).Index] (indices : Fin l → Fin m) (j : Fin l) :
    DecidableEq ((P.selectConstraints indices).constraint j).Index := inferInstanceAs
      (DecidableEq (P.constraint (indices j)).Index)

theorem System.selectConstraints_preserves_solutions (P : System X A m) (indices : Fin l → Fin m) :
    P.Solutions ⊆ (P.selectConstraints indices).Solutions := fun _ ha j => ha (indices j)

theorem System.selectConstraints_preserves_restrictedSolutions (P : System X A m)
    (indices : Fin l → Fin m) (D : ∀ x, Set (A x)) :
    P.restrictedSolutions D ⊆ (P.selectConstraints indices).restrictedSolutions D :=
  fun _ ha => ⟨P.selectConstraints_preserves_solutions indices ha.1, ha.2⟩

def ConstraintPath.includeSelection {P : System X A m} (indices : Fin l → Fin m) :
    {x y : X} → ConstraintPath (P.selectConstraints indices) x y → ConstraintPath P x y
  | _, _, .nil x => .nil x
  | _, _, .step j i i' => .step (indices j) i i'
  | _, _, .transport h => .transport h
  | _, _, .append p q => .append (p.includeSelection indices) (q.includeSelection indices)

theorem ConstraintPath.includeSelection_supports_iff {P : System X A m} (indices : Fin l → Fin m)
    {x y : X} (path : ConstraintPath (P.selectConstraints indices) x y) (a : A x) (b : A y) :
    (path.includeSelection indices).Supports a b ↔ path.Supports a b := by
  induction path with
  | nil => rfl
  | step => rfl
  | transport => rfl
  | append p q ihp ihq => simp only [includeSelection, Supports, ihp, ihq]

theorem System.selectConstraints_cycle {P : System X A m} (indices : Fin l → Fin m)
    (hcycle : P.IsPathCycleConsistent) : (P.selectConstraints indices).IsPathCycleConsistent := by
  intro x a path
  exact (path.includeSelection_supports_iff indices a a).mp (hcycle x a (path.includeSelection indices))

theorem ForkData.selectConstraints {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x} (F : ForkData P w) (indices : Fin l → Fin m) :
    ForkData (P.selectConstraints indices) w :=
  ⟨fun j => F.critical (indices j), fun j => F.subdirect (indices j), fun j => F.rectangular (indices j)⟩

end ImpDichotomy.CSP.Heterogeneous
