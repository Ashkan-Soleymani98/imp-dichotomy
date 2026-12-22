import ImpDichotomy.CSP.PrimeAffineCatalogue
import ImpDichotomy.Algebra.LinearProducts

/-!
# Equations for heterogeneous finite linear coordinates

Each variable retains its own chosen prime-product representation. The
flattening records the originating variable and its local coordinate;
this is the information used by an indexed global matrix writer.
-/

namespace ImpDichotomy.CSP.HeterogeneousAffine

open Algebra
open scoped BigOperators

variable {I : Type} [Fintype I] {A : I → Type} {k : ℕ}
variable {w : ∀ i, (Fin k → A i) → A i} (W : ∀ i, LinearWitness (w i))

abbrev Coordinate := (i : I) × Fin (W i).dimension

noncomputable def coordinateEquiv : Coordinate W ≃ Fin (Fintype.card (Coordinate W)) :=
  Fintype.equivFin _

noncomputable def prime (j : Fin (Fintype.card (Coordinate W))) : ℕ :=
  (W ((coordinateEquiv W).symm j).1).prime ((coordinateEquiv W).symm j).2

theorem prime_isPrime (j : Fin (Fintype.card (Coordinate W))) : (prime W j).Prime :=
  (W ((coordinateEquiv W).symm j).1).isPrime ((coordinateEquiv W).symm j).2

noncomputable def flattenNative : (∀ i, A i) ≃
    (∀ j : Coordinate W, ZMod ((W j.1).prime j.2)) where
  toFun row j := (W j.1).equiv (row j.1) j.2
  invFun row i := (W i).equiv.symm (fun j => row ⟨i, j⟩)
  left_inv := by
    intro row
    funext i
    exact (W i).equiv.symm_apply_apply (row i)
  right_inv := by
    intro row
    funext j
    exact congrFun ((W j.1).equiv.apply_symm_apply (fun q => row ⟨j.1, q⟩)) j.2

noncomputable def flatten : (∀ i, A i) ≃ (∀ j, ZMod (prime W j)) :=
  (flattenNative W).trans
    (Equiv.piCongrLeft' (fun j : Coordinate W => ZMod ((W j.1).prime j.2)) (coordinateEquiv W))

@[simp]
theorem flatten_apply (row : ∀ i, A i) (j : Fin (Fintype.card (Coordinate W))) :
    flatten W row j = (W ((coordinateEquiv W).symm j).1).equiv
      (row ((coordinateEquiv W).symm j).1) ((coordinateEquiv W).symm j).2 := rfl

noncomputable def flattenHom :
    OperationHom (fun (args : Fin k → ∀ i, A i) i => w i (fun q => args q i))
      (sumOperation (G := ∀ j, ZMod (prime W j)) (k := k)) where
  toFun := flatten W
  map_operation := by
    intro args
    funext j
    simpa only [flatten_apply, sumOperation, Finset.sum_apply] using
      congrFun ((W ((coordinateEquiv W).symm j).1).map_operation
        (fun q => args q ((coordinateEquiv W).symm j).1)) ((coordinateEquiv W).symm j).2

def tableImage (R : Set (∀ i, A i)) : Set (∀ j, ZMod (prime W j)) := flatten W '' R

theorem mem_tableImage_iff (R : Set (∀ i, A i)) (row : ∀ i, A i) :
    flatten W row ∈ tableImage W R ↔ row ∈ R := by
  constructor
  · rintro ⟨a, ha, heq⟩
    exact (flatten W).injective heq ▸ ha
  · intro h
    exact ⟨row, h, rfl⟩

theorem tableImage_closed {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (fun (args : Fin k → ∀ i, A i) i => w i (fun q => args q i)) R) :
    IsSubuniverse (sumOperation (G := ∀ j, ZMod (prime W j)) (k := k)) (tableImage W R) :=
  (flattenHom W).image_isSubuniverse hR

noncomputable def catalogue (R : Set (∀ i, A i)) : Finset (PrimeAffine.MixedEquation (prime W)) :=
  PrimeAffine.equationCatalogue (prime W) (prime_isPrime W) (tableImage W R)

theorem mem_iff_catalogue (hk : 2 ≤ k) (hid : ∀ i, IsIdempotent (w i))
    {R : Set (∀ i, A i)}
    (hR : IsSubuniverse (fun (args : Fin k → ∀ i, A i) i => w i (fun q => args q i)) R) (row : ∀ i, A i) :
    row ∈ R ↔ ∀ e ∈ catalogue W R, e.Holds (prime W) (flatten W row) := by
  have hidProduct : IsIdempotent (fun (args : Fin k → ∀ i, A i) i => w i (fun q => args q i)) := by
    intro a
    funext i
    exact hid i (a i)
  have hidSum := (flattenHom W).idempotent_of_surjective (flatten W).surjective hidProduct
  rw [←mem_tableImage_iff W R row]
  exact PrimeAffine.mem_iff_equationCatalogue (prime W) (prime_isPrime W)
    hk hidSum (tableImage_closed W hR) _

theorem false_mem_catalogue_iff (R : Set (∀ i, A i)) :
    none ∈ catalogue W R ↔ R = ∅ := by
  rw [catalogue, PrimeAffine.false_mem_equationCatalogue_iff]
  exact Set.image_eq_empty

end ImpDichotomy.CSP.HeterogeneousAffine
