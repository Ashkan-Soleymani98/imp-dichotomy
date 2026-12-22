import ImpDichotomy.CSP.LinearThreeCorners

/-! # Keeping both outer edges in the linear three-corner construction -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} [Finite D] [Finite E] {r : ℕ}
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}

theorem linear_three_corner_square
    (hw : IsIdempotent w) (hu : IsIdempotent u) (hr : 2 ≤ r)
    {R : Set (D × E)} (hR : CompatibleRelation w u R)
    {A : Set D} {B : Set E} (hA : IsLinearSubuniverse w A) (hB : IsLinearSubuniverse u B)
    {a a' : D} {b b' : E} (ha : a ∈ A) (hb : b ∈ B)
    (h₁ : (a, b') ∈ R) (h₂ : (a', b) ∈ R) (h₃ : (a', b') ∈ R) :
    ∃ x ∈ A, ∃ y ∈ B, (x, y) ∈ R ∧ (x, b') ∈ R ∧ (a', y) ∈ R := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have h' := congrArg Fin.val h; change 0 = 1 at h'; omega
  have hrows : ∀ q : Fin r, (oneException a' a i q, oneException b' b j q) ∈ R := by
    intro q
    by_cases hqi : q = i
    · subst q
      simpa only [oneException, if_pos rfl, if_neg hij] using h₁
    · by_cases hqj : q = j
      · subst q
        simpa only [oneException, if_neg hqi, if_pos rfl] using h₂
      · simpa only [oneException, if_neg hqi, if_neg hqj] using h₃
  refine ⟨pointed w i a' a, IsLinearSubuniverse.pointed_mem hA hr i a' a ha,
    pointed u j b' b, IsLinearSubuniverse.pointed_mem hB hr j b' b hb, hR _ _ hrows, ?_, ?_⟩
  · have h := hR (oneException a' a i) (fun _ => b') (fun q => by
      by_cases hq : q = i
      · simpa only [oneException, if_pos hq] using h₁
      · simpa only [oneException, if_neg hq] using h₃)
    rwa [hu] at h
  · have h := hR (fun _ => a') (oneException b' b j) (fun q => by
      by_cases hq : q = j
      · simpa only [oneException, if_pos hq] using h₂
      · simpa only [oneException, if_neg hq] using h₃)
    rwa [hw] at h

end ImpDichotomy.CSP.AlgebraicReductions
