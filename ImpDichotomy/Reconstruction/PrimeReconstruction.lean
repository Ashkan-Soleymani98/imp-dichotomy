import ImpDichotomy.Reconstruction.DiagonalSpanning
import ImpDichotomy.Reconstruction.Cyclic
import ImpDichotomy.Reconstruction.Numerical

/-!
# Reconstruction from a prime-arity cyclic operation

The cyclic congruence, rational diagonal-spanning theorem, absorbing-subspace
distributivity, and finite gluing are combined here. The resulting reconstruction
theorems have no diagonal-spanning or kernel-distributivity hypothesis remaining.
-/

namespace ImpDichotomy.Reconstruction

variable {p : ℕ} [Fact p.Prime] {X D : Type} [Fintype X] [Fintype D]

/-- Lemma 3.2 for the actual blockwise multilinear extension. -/
theorem blockwiseExtension_diagonallySpanning
    (d : ℕ) (t : (ZMod p → D) → D) (hcyc : IsTranslationCyclic t)
    (hidem : ∀ a : D, t (fun _ => a) = a) :
    DiagonallySpanning (blockwiseExtension (X := X) d t) := by
  classical
  intro H hH
  let C : Type := (S : SmallSupport X d) × (S.val → D)
  let e : (C → ℚ) ≃ₗ[ℚ] IndicatorSpace X D d :=
    LinearEquiv.piCurry ℚ (fun (S : SmallSupport X d) (_ : S.val → D) => ℚ)
  let J : Submodule ℚ (C → ℚ) := H.comap e.toLinearMap
  let Φ : (C → ℚ) → (C → ℚ) :=
    fun v => e.symm (blockwiseExtension d t (fun _ => e v))
  have hclosed : ∀ v ∈ J, Φ v ∈ J := by
    intro v hv
    change e (e.symm (blockwiseExtension d t (fun _ => e v))) ∈ H
    rw [e.apply_symm_apply]
    exact hH _ (fun _ => hv)
  have hcong (z : C → ℤ) (_hz : intVector z ∈ J) :
      ∃ w : C → ℤ, Φ (intVector z) - intVector z = (p : ℚ) • intVector w := by
    obtain ⟨w, hw⟩ := blockwiseExtension_diagonal_congr d t hcyc hidem
      (fun S a => z ⟨S, a⟩)
    refine ⟨fun c => w c.1 c.2, ?_⟩
    funext c
    exact congrFun (congrFun hw c.1) c.2
  have hs := span_image_eq_of_integer_congruence J Φ hclosed p
    (Fact.out : p.Prime).two_le hcong
  have hmap : J.map e.toLinearMap = H :=
    Submodule.map_comap_eq_of_surjective e.surjective H
  have htransport := congrArg
    (fun U : Submodule ℚ (C → ℚ) => U.map e.toLinearMap) hs
  change (Submodule.span ℚ (Φ '' (J : Set (C → ℚ)))).map e.toLinearMap =
    J.map e.toLinearMap at htransport
  rw [Submodule.map_span, hmap] at htransport
  have hset : e '' (Φ '' (J : Set (C → ℚ))) =
      Set.range (fun u : H => blockwiseExtension d t (fun _ => u.val)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨⟨e v, hv⟩, ?_⟩
      change blockwiseExtension d t (fun _ => e v) =
        e (e.symm (blockwiseExtension d t (fun _ => e v)))
      rw [e.apply_symm_apply]
    · rintro ⟨u, rfl⟩
      refine ⟨Φ (e.symm u.val), ⟨e.symm u.val, ?_, rfl⟩, ?_⟩
      · change e (e.symm u.val) ∈ H
        rw [e.apply_symm_apply]
        exact u.property
      · simp only [Φ, e.apply_symm_apply]
  change Submodule.span ℚ (e '' (Φ '' (J : Set (C → ℚ)))) = H at htransport
  rw [hset] at htransport
  exact htransport

/-- Theorem 3.5: prime cyclic preservation makes pairwise block projections
determine the complete indicator span. -/
theorem cyclic_mem_indicatorSpan_iff_pairs
    (d : ℕ) (t : (ZMod p → D) → D) (hcyc : IsTranslationCyclic t)
    (hidem : ∀ a : D, t (fun _ => a) = a)
    (R : Set (X → D)) (hR : PreservesRelation t R)
    (z : IndicatorSpace X D d) :
    z ∈ indicatorSpan d R ↔ ∀ S T, (z S, z T) ∈ pairSpace d R S T := by
  exact mem_indicatorSpan_iff_pairs d t
    (blockwiseExtension_diagonallySpanning d t hcyc hidem)
    (0 : ZMod p) 1 zero_ne_one R hR z

variable [DecidableEq X]

/-- Projections on at most `2d` variables determine the indicator span for
relations preserved by the same prime-arity cyclic idempotent operation. -/
theorem cyclic_indicatorSpan_eq_of_small_projections
    (d : ℕ) (t : (ZMod p → D) → D) (hcyc : IsTranslationCyclic t)
    (hidem : ∀ a : D, t (fun _ => a) = a)
    (R R' : Set (X → D)) (hR : PreservesRelation t R) (hR' : PreservesRelation t R')
    (hp : ∀ U : Finset X, U.card ≤ 2 * d →
      relationProjection U R = relationProjection U R') :
    indicatorSpan d R = indicatorSpan d R' := by
  exact indicatorSpan_eq_of_small_projections d t
    (blockwiseExtension_diagonallySpanning d t hcyc hidem)
    (0 : ZMod p) 1 zero_ne_one R R' hR hR' hp

/-- The numerical degree-at-most-`d` evaluation span is likewise determined by
the projections on at most `2d` variables, using the original rational labels. -/
theorem cyclic_numericalSpan_eq_of_small_projections
    (d : ℕ) (label : D → ℚ) (t : (ZMod p → D) → D)
    (hcyc : IsTranslationCyclic t) (hidem : ∀ a : D, t (fun _ => a) = a)
    (R R' : Set (X → D)) (hR : PreservesRelation t R) (hR' : PreservesRelation t R')
    (hp : ∀ U : Finset X, U.card ≤ 2 * d →
      relationProjection U R = relationProjection U R') :
    numericalSpan d label R = numericalSpan d label R' := by
  apply numericalSpan_eq_of_indicatorSpan_eq
  exact cyclic_indicatorSpan_eq_of_small_projections d t hcyc hidem R R' hR hR' hp

end ImpDichotomy.Reconstruction
