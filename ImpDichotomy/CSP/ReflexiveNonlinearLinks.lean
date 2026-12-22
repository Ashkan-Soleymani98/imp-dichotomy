import ImpDichotomy.CSP.UniformCenterEssentiality
import ImpDichotomy.CSP.KeyRelations

/-!
# The actual length-three absorbing/central linkage of source 8.7

The internal variables are grouped into their actual product carrier E.
Three genuine solution witnesses give the three all-but-one-good rows of
the source ternary pp relation.  Binary absorption or the proved center
essentiality exclusion forces a row with all three internal witnesses in
the reduced block.  The result explicitly supplies a three-edge reduced
path; no linked-reduction principle is assumed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {k : ℕ}

def threeStepInternal (R : D → D → E → Prop) (B : Set D) (a b : D) : Set (Fin 3 → E) :=
  {z | ∃ x ∈ B, ∃ y ∈ B, R a x (z 0) ∧ R x y (z 1) ∧ R y b (z 2)}

theorem threeStepInternal_closed
    {w : (Fin k → D) → D} {u : (Fin k → E) → E}
    (hw : IsIdempotent w) {B : Set D} (hB : IsSubuniverse w B)
    {R : D → D → E → Prop}
    (hR : ∀ x y z, (∀ q, R (x q) (y q) (z q)) → R (w x) (w y) (u z))
    (a b : D) : IsSubuniverse (powerOperation u) (threeStepInternal R B a b) := by
  classical
  intro z hz
  choose x hx y hy hax hxy hyb using hz
  refine ⟨w x, hB x hx, w y, hB y hy, ?_, ?_, ?_⟩
  · have h := hR (fun _ => a) x (fun q => z q 0) hax
    rwa [hw a] at h
  · exact hR x y (fun q => z q 1) hxy
  · have h := hR y (fun _ => b) (fun q => z q 2) hyb
    rwa [hw b] at h

theorem threeStepInternal_allButOne
    {R : D → D → E → Prop} {B : Set D} {G : Set E} {a b : D}
    (ha : a ∈ B) (hb : b ∈ B)
    (haa : ∃ z ∈ G, R a a z) (hbb : ∃ z ∈ G, R b b z)
    (hab : ∃ z, R a b z) :
    ∀ i : Fin 3, ∃ z ∈ threeStepInternal R B a b, ∀ j, j ≠ i → z j ∈ G := by
  obtain ⟨za, hza, hRaa⟩ := haa
  obtain ⟨zb, hzb, hRbb⟩ := hbb
  obtain ⟨zab, hRab⟩ := hab
  intro i
  fin_cases i
  · refine ⟨![zab, zb, zb], ⟨b, hb, b, hb, hRab, hRbb, hRbb⟩, ?_⟩
    intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · exact hzb
    · exact hzb
  · refine ⟨![za, zab, zb], ⟨a, ha, b, hb, hRaa, hRab, hRbb⟩, ?_⟩
    intro j hj
    fin_cases j
    · exact hza
    · exact False.elim (hj rfl)
    · exact hzb
  · refine ⟨![za, za, zab], ⟨a, ha, a, ha, hRaa, hRaa, hRab⟩, ?_⟩
    intro j hj
    fin_cases j
    · exact hza
    · exact hza
    · exact False.elim (hj rfl)

set_option maxHeartbeats 400000 in
theorem reflexive_binaryAbsorbing_three_step
    {w : (Fin k → D) → D} {u : (Fin k → E) → E}
    (hw : IsIdempotent w) {B : Set D} (hB : IsSubuniverse w B)
    {R : D → D → E → Prop}
    (hR : ∀ x y z, (∀ q, R (x q) (y q) (z q)) → R (w x) (w y) (u z))
    {G : Set E} (hG : BinaryAbsorbs u Set.univ G)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B)
    (haa : ∃ z ∈ G, R a a z) (hbb : ∃ z ∈ G, R b b z) (hab : ∃ z, R a b z) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z₀ ∈ G, ∃ z₁ ∈ G, ∃ z₂ ∈ G,
      R a x z₀ ∧ R x y z₁ ∧ R y b z₂ := by
  classical
  have hclosed := threeStepInternal_closed hw hB hR a b
  have hgood : ∃ z ∈ threeStepInternal R B a b, ∀ i, z i ∈ G := by
    by_contra hnone
    have hE : RelativeEssential G (threeStepInternal R B a b) :=
      ⟨fun z hz hzg => hnone ⟨z, hz, hzg⟩, threeStepInternal_allButOne ha hb haa hbb hab⟩
    obtain ⟨term, ht⟩ := hG.witness
    have hlt := hE.arity_lt_absorbingTerm hclosed (by decide : 0 < 2) term ht
    norm_num at hlt
  obtain ⟨z, hpath, hz⟩ := hgood
  obtain ⟨x, hx, y, hy, hax, hxy, hyb⟩ := hpath
  exact ⟨x, hx, y, hy, z 0, hz 0, z 1, hz 1, z 2, hz 2, hax, hxy, hyb⟩

theorem reflexive_central_three_step [Finite E]
    {w : (Fin k → D) → D} {u : (Fin k → E) → E}
    (hw : IsIdempotent w) (hk : 2 ≤ k) {B : Set D} (hB : IsSubuniverse w B)
    {R : D → D → E → Prop}
    (hR : ∀ x y z, (∀ q, R (x q) (y q) (z q)) → R (w x) (w y) (u z))
    {G : Set E} (hG : IsCenter u G)
    {a b : D} (ha : a ∈ B) (hb : b ∈ B)
    (haa : ∃ z ∈ G, R a a z) (hbb : ∃ z ∈ G, R b b z) (hab : ∃ z, R a b z) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z₀ ∈ G, ∃ z₁ ∈ G, ∃ z₂ ∈ G,
      R a x z₀ ∧ R x y z₁ ∧ R y b z₂ := by
  classical
  have hclosed := threeStepInternal_closed hw hB hR a b
  have hgood : ∃ z ∈ threeStepInternal R B a b, ∀ i, z i ∈ G := by
    by_contra hnone
    have hE : RelativeEssential G (threeStepInternal R B a b) :=
      ⟨fun z hz hzg => hnone ⟨z, hz, hzg⟩, threeStepInternal_allButOne ha hb haa hbb hab⟩
    exact hG.no_relativeEssential_of_card_ge_three hk hclosed hE (by decide)
  obtain ⟨z, hpath, hz⟩ := hgood
  obtain ⟨x, hx, y, hy, hax, hxy, hyb⟩ := hpath
  exact ⟨x, hx, y, hy, z 0, hz 0, z 1, hz 1, z 2, hz 2, hax, hxy, hyb⟩

end ImpDichotomy.CSP.AlgebraicReductions
