import ImpDichotomy.CSP.PCFunctionalCoordinates
import ImpDichotomy.CSP.ThreeCoordinateSlices
import ImpDichotomy.CSP.PCSquareRelations

/-!
# The full-projection obstruction in Zhuk Lemma 7.13

A proper compatible relation with full deletion projections cannot have
two PC coordinates and a third distinct coordinate under the stated
absorber/center exclusions. Each PC coordinate has unique completion by
the actual full-fiber/center argument. Fixing all but these three
coordinates then gives the checked four-corner PC contradiction.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} {r : ℕ}

theorem false_of_full_deletions_two_pc_coordinates
    (w : ∀ l, (Fin r → A l) → A l) (hw : ∀ l, IsSpecialWeakNearUnanimity (w l))
    {R : Set (∀ l, A l)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hproper : R ≠ Set.univ) (hdelete : HasFullDeletionProjections R)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    [Fintype (A i)] [Fintype (A j)]
    (hpcI : PolynomiallyComplete (w i)) (hpcJ : PolynomiallyComplete (w j))
    (hnoI : NoProperBinaryAbsorber (w i)) (hnoJ : NoProperBinaryAbsorber (w j))
    (hnocenter : ∀ l, NoProperCenter (w l)) : False := by
  classical
  obtain ⟨base, _⟩ := (Set.ne_univ_iff_exists_notMem R).mp hproper
  letI : Nonempty (A k) := ⟨base k⟩
  letI : Nontrivial (A j) := hdelete.coordinate_nontrivial hproper j
  have hdetI := pc_coordinate_determined w hw hR hproper hdelete i k hik hpcI hnoI
    (fun l _ => hnocenter l)
  have hdetJ := pc_coordinate_determined w hw hR hproper hdelete j k hjk hpcJ hnoJ
    (fun l _ => hnocenter l)
  let T := threeSlice base k i j R
  have hT : CompatibleRelation (Algebra.productOperation (w k) (w i)) (w j) T :=
    threeSlice_compatible w (fun l => (hw l).1.1) base k i j hR
  have hQfunctional : ∀ p q q' z, ((p, q), z) ∈ T → ((p, q'), z) ∈ T → q = q' := by
    intro p q q' z hpq hpq'
    have heq := threeSliceRow_update_middle base k i j hij p q q' z
    have hcoords : ∀ l, l ≠ i → threeSliceRow base k i j p q z l =
        threeSliceRow base k i j p q' z l := by
      intro l hli
      have h := congrFun heq l
      simpa only [Function.update_of_ne hli] using h
    have h := hdetI _ hpq _ hpq' hcoords
    simpa only [threeSliceRow_middle base k i j hij] using h
  have hKfunctional : ∀ p q z z', ((p, q), z) ∈ T → ((p, q), z') ∈ T → z = z' := by
    intro p q z z' hpq hpq'
    have heq : Function.update (threeSliceRow base k i j p q z) j z' =
        threeSliceRow base k i j p q z' := by
      simp only [threeSliceRow, Function.update_idem]
    have hcoords : ∀ l, l ≠ j → threeSliceRow base k i j p q z l =
        threeSliceRow base k i j p q z' l := by
      intro l hlj
      have h := congrFun heq l
      simpa only [Function.update_of_ne hlj] using h
    have h := hdetJ _ hpq _ hpq' hcoords
    simpa only [threeSliceRow_last] using h
  exact false_of_pc_square_functional hpcJ hT
    (hdelete.threeSlice_pair_first_second base k i j)
    (hdelete.threeSlice_pair_first_last base k i j hij)
    (hdelete.threeSlice_pair_second_last base k i j hik.symm hjk.symm)
    hQfunctional hKfunctional

end ImpDichotomy.CSP.AlgebraicReductions
