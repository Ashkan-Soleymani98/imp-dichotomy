import ImpDichotomy.CSP.PCFullFiberSlices

/-!
# Functional PC coordinates in a full-projection relation

Combining the proved full-fiber exclusion with Lemma 7.12 gives actual
unique completion in each PC coordinate of a proper relation whose
deletion projections are full. A singleton coordinate would make such
a relation full, so its PC coordinate is also proved nontrivial.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type}

theorem HasFullDeletionProjections.chart_subdirect {R : Set (∀ i, A i)}
    (hR : HasFullDeletionProjections R) (j k : I) (hjk : j ≠ k) (base : ∀ i, A i) :
    IsSubdirect (coordinateChart R j) := by
  classical
  constructor
  · intro a
    obtain ⟨row, hrow, hmatch⟩ := hR.extend k (Function.update base j a)
    refine ⟨fun q : OtherIndex j => row q.val, row, hrow, ?_, fun _ => rfl⟩
    simpa only [Function.update_self] using hmatch j hjk
  · intro tail
    let assembled := (Equiv.piSplitAt j A).symm (base j, tail)
    obtain ⟨row, hrow, hmatch⟩ := hR.extend j assembled
    refine ⟨row j, row, hrow, rfl, ?_⟩
    intro q
    have hcoord : assembled q.val = tail q :=
      congrArg (fun p : A j × ((q : OtherIndex j) → A q.val) => p.2 q)
        ((Equiv.piSplitAt j A).apply_symm_apply (base j, tail))
    exact (hmatch q.val q.property).trans hcoord

theorem HasFullDeletionProjections.eq_univ_of_subsingleton_coordinate
    {R : Set (∀ i, A i)} (hR : HasFullDeletionProjections R)
    (j : I) [Subsingleton (A j)] : R = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro row
  obtain ⟨other, hother, hmatch⟩ := hR.extend j row
  have heq : other = row := by
    funext i
    by_cases hij : i = j
    · subst i
      exact Subsingleton.elim _ _
    · exact hmatch i hij
  exact heq ▸ hother

theorem HasFullDeletionProjections.coordinate_nontrivial
    {R : Set (∀ i, A i)} (hR : HasFullDeletionProjections R)
    (hproper : R ≠ Set.univ) (j : I) : Nontrivial (A j) := by
  rcases subsingleton_or_nontrivial (A j) with hs | ht
  · letI := hs
    exact (hproper (hR.eq_univ_of_subsingleton_coordinate j)).elim
  · exact ht

def CoordinateDetermined (R : Set (∀ i, A i)) (j : I) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, (∀ i, i ≠ j → a i = b i) → a j = b j

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} [Fintype I] {A : I → Type} {r : ℕ}

theorem pc_coordinate_unique_completion
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hproper : R ≠ Set.univ) (hdelete : HasFullDeletionProjections R)
    (j k : I) (hjk : j ≠ k) [Fintype (A j)]
    (hpc : PolynomiallyComplete (w j)) (hno : NoProperBinaryAbsorber (w j))
    (hnocenter : ∀ i, i ≠ j → NoProperCenter (w i)) :
    ∀ tail : (q : OtherIndex j) → A q.val,
      ∃! a : A j, (a, tail) ∈ coordinateChart R j := by
  classical
  obtain ⟨base, _⟩ := (Set.ne_univ_iff_exists_notMem R).mp hproper
  rcases hpc.subdirect_functional_or_full_fiber (coordinateChart_compatible w hR j)
      (hdelete.chart_subdirect j k hjk base) with hfun | hfull
  · exact hfun
  · exact (no_full_fiber_of_full_deletions w hw hR hproper hdelete j hno hnocenter hfull).elim

theorem pc_coordinate_determined
    (w : ∀ i, (Fin r → A i) → A i) (hw : ∀ i, IsSpecialWeakNearUnanimity (w i))
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (Relations.productOperation w) R)
    (hproper : R ≠ Set.univ) (hdelete : HasFullDeletionProjections R)
    (j k : I) (hjk : j ≠ k) [Fintype (A j)]
    (hpc : PolynomiallyComplete (w j)) (hno : NoProperBinaryAbsorber (w j))
    (hnocenter : ∀ i, i ≠ j → NoProperCenter (w i)) : CoordinateDetermined R j := by
  have hfun := pc_coordinate_unique_completion w hw hR hproper hdelete j k hjk hpc hno hnocenter
  intro a ha b hb hab
  apply (hfun (fun q : OtherIndex j => a q.val)).unique
  · exact coordinateChart_of_row ha
  · exact ⟨b, hb, rfl, fun q => (hab q.val q.property).symm⟩

end ImpDichotomy.CSP.AlgebraicReductions
