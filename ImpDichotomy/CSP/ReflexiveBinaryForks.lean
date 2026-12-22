import ImpDichotomy.CSP.RectangularForks

/-!
# A reflexive rectangular binary relation equals its coordinate fork

This is the elementary congruence fact used for each actual reduced
binary key relation in source9.11.  Reflexivity supplies subdirectness;
rectangularity makes the relation equal its first-coordinate fork and
therefore an actual congruence when the operation preserves it.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ}

def binaryPairs (R : Set (Fin 2 → D)) : Set (D × D) := {p | ![p.1, p.2] ∈ R}

theorem subdirect_of_binary_reflexive {R : Set (Fin 2 → D)}
    (hrefl : ∀ a : D, (fun _ => a) ∈ R) : IsSubdirectRelation R :=
  fun _ a => ⟨fun _ => a, hrefl a, rfl⟩

theorem coordinateFork_eq_binaryPairs_of_reflexive {R : Set (Fin 2 → D)}
    (hrefl : ∀ a : D, (fun _ => a) ∈ R) (hrect : RectangularAt R 0) :
    coordinateFork R 0 = binaryPairs R := by
  ext p
  constructor
  · intro hab
    have h := hrect (fun _ => p.2) (hrefl p.2) p.1 (coordinateFork_symm hab)
    have heq : Function.update (fun _ : Fin 2 => p.2) 0 p.1 = ![p.1, p.2] := by
      funext i
      fin_cases i <;> simp
    change ![p.1, p.2] ∈ R
    exact heq ▸ h
  · intro hab
    refine ⟨![p.1, p.2], hab, rfl, ?_⟩
    have heq : Function.update (![p.1, p.2] : Fin 2 → D) 0 p.2 = fun _ => p.2 := by
      funext i
      fin_cases i <;> simp
    rw [heq]
    exact hrefl p.2

def binaryReflexiveCongruence {w : (Fin k → D) → D} {R : Set (Fin 2 → D)}
    (hR : IsSubuniverse (Relations.productOperation (fun _ => w)) R)
    (hrefl : ∀ a : D, (fun _ => a) ∈ R) (hrect : RectangularAt R 0) : OperationCongruence w :=
  coordinateCongruence (fun _ => w) hR (subdirect_of_binary_reflexive hrefl) 0 hrect

theorem binaryReflexiveCongruence_rel {w : (Fin k → D) → D} {R : Set (Fin 2 → D)}
    (hR : IsSubuniverse (Relations.productOperation (fun _ => w)) R)
    (hrefl : ∀ a : D, (fun _ => a) ∈ R) (hrect : RectangularAt R 0) (a b : D) :
    (binaryReflexiveCongruence hR hrefl hrect).setoid.r a b ↔ ![a, b] ∈ R := by
  change (a, b) ∈ coordinateFork R 0 ↔ (a, b) ∈ binaryPairs R
  rw [coordinateFork_eq_binaryPairs_of_reflexive hrefl hrect]

end ImpDichotomy.CSP.Relations
