import ImpDichotomy.Algebra.ActiveRainbowExclusion
import ImpDichotomy.Algebra.RegularRelations

/-!
# The relation is exactly non-rainbow in its active coordinates

Pinsker math/0211420, Lemmas 2.1.33--2.1.35, specialized to a carrier on
which indistinguishability is equality. The checked fiber coding gives an
actual product equivalence. Strong homogeneity proves the rainbow
exclusion, while inactive columns may all be filled by one fixed color.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

omit [Fintype J] in
theorem activeColorCoding_relation_iff
    {R : Set (Fin (n + 1) → D)} (hsym : TotallySymmetric R)
    (hstrong : StronglyHomogeneous R) (hh : 3 ≤ n + 1)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (hsurj : Function.Surjective f) (coding : ActiveColorCoding f)
    (hactive : ∀ t, ActiveColorColumn f t → ∀ g : J → Fin (n + 1),
      (fun c => f (Function.update g t c)) ∉ R)
    (row : Fin (n + 1) → D) :
    row ∈ R ↔ ∀ t : {t : J // ActiveColorColumn f t},
      ¬ Function.Injective (fun i => coding.equiv (row i) t) := by
  classical
  constructor
  · intro hrow t hinj
    let pre : Fin (n + 1) → J → Fin (n + 1) := fun i => Classical.choose (hsurj (row i))
    have hpre (i : Fin (n + 1)) : f (pre i) = row i := Classical.choose_spec (hsurj (row i))
    have hcolors (i : Fin (n + 1)) : coding.equiv (row i) t = pre i t.val := by
      rw [← hpre i, coding.map_eq]
    have hrainbow : Function.Injective (fun i => pre i t.val) := by
      intro i j heq
      apply hinj
      simpa only [hcolors] using heq
    have hout := color_rainbow_output_not_mem hsym hstrong hh hf t.val (fun _ => 0)
      (hactive t.val t.property _) pre hrainbow
    apply hout
    simpa only [hpre] using hrow
  · intro hrow
    let pre : Fin (n + 1) → J → Fin (n + 1) := fun i t =>
      if ht : ActiveColorColumn f t then coding.equiv (row i) ⟨t, ht⟩ else 0
    have hpre (i : Fin (n + 1)) : f (pre i) = row i := by
      apply coding.equiv.injective
      funext t
      rw [coding.map_eq]
      simp only [pre, dif_pos t.property]
    have hnon : ∀ t : J, ¬ Function.Injective (fun i => pre i t) := by
      intro t
      by_cases ht : ActiveColorColumn f t
      · simpa only [pre, dif_pos ht] using hrow ⟨t, ht⟩
      · intro hinj
        let p : Fin (n + 1) := ⟨0, by omega⟩
        let q : Fin (n + 1) := ⟨1, by omega⟩
        have hpq : p ≠ q := by
          intro h
          have hv := congrArg Fin.val h
          simp only [p, q] at hv
          omega
        apply hpq
        apply hinj
        simp only [pre, dif_neg ht]
    simpa only [hpre] using hf pre hnon

theorem exists_universalData_of_activeColorCoding [Nontrivial D]
    {R : Set (Fin (n + 1) → D)} (hsym : TotallySymmetric R)
    (hstrong : StronglyHomogeneous R) (hh : 3 ≤ n + 1)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (hsurj : Function.Surjective f) (coding : ActiveColorCoding f)
    (hactive : ∀ t, ActiveColorColumn f t → ∀ g : J → Fin (n + 1),
      (fun c => f (Function.update g t c)) ∉ R) :
    ∃ data : RegularRelations.UniversalData D (n + 1), data.relation = R := by
  classical
  let A := {t : J // ActiveColorColumn f t}
  letI : Fintype A := Fintype.ofFinite A
  obtain ⟨t, ht⟩ := activeColorColumns_nonempty f hsurj
  have hpositive : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨⟨t, ht⟩⟩
  let index := Fintype.equivFin A
  let data : RegularRelations.UniversalData D (n + 1) := {
    dimension := Fintype.card A
    positive := hpositive
    map := fun d j => coding.equiv d (index.symm j)
    surjective := by
      intro values
      obtain ⟨d, hd⟩ := coding.equiv.surjective (fun t => values (index t))
      refine ⟨d, ?_⟩
      funext j
      change coding.equiv d (index.symm j) = values j
      rw [hd]
      exact congrArg values (index.apply_symm_apply j)
  }
  refine ⟨data, ?_⟩
  ext row
  rw [activeColorCoding_relation_iff hsym hstrong hh hf hsurj coding hactive row]
  constructor
  · intro hrow t
    have hout := hrow (index t)
    simpa only [data, index.symm_apply_apply] using hout
  · intro hrow j
    exact hrow (index.symm j)

end ImpDichotomy.Algebra.OperationClone
