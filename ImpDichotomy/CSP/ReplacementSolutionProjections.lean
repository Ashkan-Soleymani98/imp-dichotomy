import ImpDichotomy.CSP.PCReplacementCoordinates

/-!
# The actual coordinate homomorphisms of a replacement solution algebra

The target carrier is the actual coordinate image, so these maps are
surjective without a subdirectness assumption on the original system.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X K : Type} {A : X → Type} {m r : ℕ}

def replacementCoordinateHom (P : System X A m) (selected : Fin m)
    (w : ∀ x, (Fin r → A x) → A x) (hP : ∀ j, (P.constraint j).Compatible w)
    {u : (Fin r → K) → K}
    {ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)}
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i))) u ζ)
    (x : X) :
    OperationHom (restrictedOperation (System.solutions_closed
      (primeReplacement_preserved selected hP hζ)))
      (restrictedOperation (replacementCoordinateSet_closed P selected w hP hζ x)) where
  toFun φ := ⟨φ.val (.inl x), originalAssignment φ.val, addedValue φ.val,
    by rw [extend_original_added]; exact φ.property, rfl⟩
  map_operation _ := rfl

theorem replacementCoordinateHom_surjective (P : System X A m) (selected : Fin m)
    (w : ∀ x, (Fin r → A x) → A x) (hP : ∀ j, (P.constraint j).Compatible w)
    {u : (Fin r → K) → K}
    {ζ : Set ((∀ i, A ((P.constraint selected).scope i)) × K)}
    (hζ : CompatibleRelation (Relations.productOperation (fun i => w ((P.constraint selected).scope i))) u ζ)
    (x : X) : Function.Surjective (replacementCoordinateHom P selected w hP hζ x) := by
  intro d
  obtain ⟨a, z, hsol, hcoord⟩ := d.property
  exact ⟨⟨extendAssignment a z, hsol⟩, Subtype.ext hcoord⟩

end ImpDichotomy.CSP.Heterogeneous
