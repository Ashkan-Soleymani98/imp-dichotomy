import ImpDichotomy.Algorithm.FiniteGeneratorClosure

/-! # Direct list access for the actual generator-closure indicator columns -/

namespace ImpDichotomy.Algorithm.FiniteGeneratorClosure

open Reconstruction

variable {D : Type} [Fintype D] {n q : ℕ}

theorem indicatorIndex_symm_get (enumeration : D ≃ Fin q) (d : ℕ)
    (i : Fin (finiteIndicatorCoordinates (n := n) enumeration d).length) :
    (finiteIndicatorCoordinateEquiv enumeration d).symm i=
      (finiteIndicatorCoordinates enumeration d).get i := by
  simp only [finiteIndicatorCoordinateEquiv,Equiv.symm_symm,
    List.Nodup.getEquivOfForallMemList_apply]

theorem coordinates_apply_index (enumeration : D ≃ Fin q) (d : ℕ)
    (v : LinearAlgebra.Row (finiteIndicatorCoordinates (n := n) enumeration d).length)
    (c : IndicatorCoordinate (Fin n) D d) :
    finiteIndicatorCoordinatesEquiv enumeration d v c.1 c.2=
      v (finiteIndicatorCoordinateEquiv enumeration d c) := rfl

theorem coordinates_apply_get (enumeration : D ≃ Fin q) (d : ℕ)
    (v : LinearAlgebra.Row (finiteIndicatorCoordinates (n := n) enumeration d).length)
    (i : Fin (finiteIndicatorCoordinates (n := n) enumeration d).length) :
    finiteIndicatorCoordinatesEquiv enumeration d v
      ((finiteIndicatorCoordinates enumeration d).get i).1
      ((finiteIndicatorCoordinates enumeration d).get i).2=v i := by
  rw [coordinates_apply_index]
  have h := (finiteIndicatorCoordinateEquiv enumeration d).apply_symm_apply i
  rw [indicatorIndex_symm_get] at h
  rw [h]

theorem column_apply_get (enumeration : D ≃ Fin q) (d : ℕ) (φ : Fin n → D)
    (i : Fin (finiteIndicatorCoordinates (n := n) enumeration d).length) :
    column enumeration d φ i=nativeIndicator enumeration d φ
      ((finiteIndicatorCoordinates enumeration d).get i).1
      ((finiteIndicatorCoordinates enumeration d).get i).2 := by
  have h := congrArg
    (fun v : IndicatorSpace (Fin n) D d => v
      ((finiteIndicatorCoordinates enumeration d).get i).1
      ((finiteIndicatorCoordinates enumeration d).get i).2)
    (coordinates_column enumeration d φ)
  dsimp only at h
  rw [coordinates_apply_get] at h
  rw [nativeIndicator_eq]
  exact h

end ImpDichotomy.Algorithm.FiniteGeneratorClosure
