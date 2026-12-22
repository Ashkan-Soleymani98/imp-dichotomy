import ImpDichotomy.CSP.ParentBridgeTransport
import ImpDichotomy.CSP.SplitCongruenceTables

/-! # Exact congruence and least-cover pairs under equality transport -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X : Type} {A : X → Type} {k : ℕ} {w : ∀ x, (Fin k → A x) → A x}

theorem castValue_parent_trans {Y : Type} (parent : Y → X) {y y' : Y} {x : X}
    (e : y=y') (f : parent y'=x) (a : A (parent y)) :
    castValue (A := A) f (castValue (A := fun z => A (parent z)) e a) =
      castValue (A := A) ((congrArg parent e).trans f) a := by
  cases e
  cases f
  rfl

theorem transportCongruence_pairs_iff {x y : X} (e : x=y) (c : OperationCongruence (w x))
    (a b : A y) :
    (a,b) ∈ congruencePairs (transportCongruence e c) ↔
      (castValue e.symm a,castValue e.symm b) ∈ congruencePairs c := by
  cases e
  rfl

theorem chosenStableCover_transportCongruence_iff [∀ z, Finite (A z)] {x y : X} (e : x=y)
    (c : OperationCongruence (w x)) (hc : IsIrreducibleCongruence c) (a b : A y) :
    (a,b) ∈ chosenStableCover (transportCongruence_irreducible e hc) ↔
      (castValue e.symm a,castValue e.symm b) ∈ chosenStableCover hc := by
  cases e
  rfl

end ImpDichotomy.CSP.Heterogeneous
