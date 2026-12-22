import ImpDichotomy.CSP.SmallBridgePrimeCertificate

/-!
# The actual no-smaller-carrier case of the bridge induction

For a reflexive compatible binary relation with an off-diagonal pair, if
no proper subuniverse contains such a pair then every proper subuniverse
is subsingleton.  Rows and columns of an off-diagonal pair are forced to
be full; a third carrier element makes the whole relation full.  A proper
subuniverse containing two elements itself supplies that third element.

Thus the prime-certificate base case proved using the actual simple
classification applies to the precise local case of Zhuk Theorem 8.17.
No two-element clone classification or unproved richness theorem is used.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def NoProperOffDiagonalSubuniverse (w : (Fin k → D) → D) (ω : Set (D × D)) : Prop :=
  ∀ S : Set D, IsSubuniverse w S → S ≠ Set.univ →
    ∀ a ∈ S, ∀ b ∈ S, (a, b) ∈ ω → a = b

theorem full_row_of_offDiagonal
    (hid : IsIdempotent w) {ω : Set (D × D)} (hω : CompatibleRelation w w ω)
    (hrefl : ∀ a : D, (a, a) ∈ ω) (hno : NoProperOffDiagonalSubuniverse w ω)
    {a b : D} (hab : (a, b) ∈ ω) (hne : a ≠ b) :
    ∀ z : D, (a, z) ∈ ω := by
  let S : Set D := {z | (a, z) ∈ ω}
  have hS : IsSubuniverse w S := by
    intro v hv
    have h := hω (fun _ => a) v hv
    simpa only [hid a] using h
  have hfull : S = Set.univ := by
    by_contra hproper
    exact hne (hno S hS hproper a (hrefl a) b hab hab)
  intro z
  have hz : z ∈ S := hfull.symm ▸ Set.mem_univ z
  exact hz

theorem full_column_of_offDiagonal
    (hid : IsIdempotent w) {ω : Set (D × D)} (hω : CompatibleRelation w w ω)
    (hrefl : ∀ a : D, (a, a) ∈ ω) (hno : NoProperOffDiagonalSubuniverse w ω)
    {a b : D} (hab : (a, b) ∈ ω) (hne : a ≠ b) :
    ∀ z : D, (z, b) ∈ ω := by
  let S : Set D := {z | (z, b) ∈ ω}
  have hS : IsSubuniverse w S := by
    intro v hv
    have h := hω v (fun _ => b) hv
    simpa only [hid b] using h
  have hfull : S = Set.univ := by
    by_contra hproper
    exact hne (hno S hS hproper a hab b (hrefl b) hab)
  intro z
  have hz : z ∈ S := hfull.symm ▸ Set.mem_univ z
  exact hz

theorem full_of_offDiagonal_and_third
    (hid : IsIdempotent w) {ω : Set (D × D)} (hω : CompatibleRelation w w ω)
    (hrefl : ∀ a : D, (a, a) ∈ ω) (hno : NoProperOffDiagonalSubuniverse w ω)
    {x y z : D} (hxy : (x, y) ∈ ω) (hne : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    ω = Set.univ := by
  have hrow := full_row_of_offDiagonal hid hω hrefl hno hxy hne
  have hcol := full_column_of_offDiagonal hid hω hrefl hno hxy hne
  have hcolz := full_column_of_offDiagonal hid hω hrefl hno (hrow z) hzx.symm
  have hrowy := full_row_of_offDiagonal hid hω hrefl hno (hcolz y) hzy.symm
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  by_cases hay : a = y
  · exact hay.symm ▸ hrowy b
  · exact full_row_of_offDiagonal hid hω hrefl hno (hcol a) hay b

/-- This derives the complete local algebraic base condition even when
the carrier has exactly two elements and the pair relation is not full. -/
theorem smallProper_of_no_proper_offDiagonal
    (hid : IsIdempotent w) {ω : Set (D × D)} (hω : CompatibleRelation w w ω)
    (hrefl : ∀ a : D, (a, a) ∈ ω) (hno : NoProperOffDiagonalSubuniverse w ω)
    (hoff : ∃ x y : D, (x, y) ∈ ω ∧ x ≠ y) : SmallProperSubuniverses w := by
  classical
  intro S hS hproper a ha b hb
  by_contra hab
  obtain ⟨x, y, hxy, hne⟩ := hoff
  obtain ⟨z, _, hz⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr hproper)
  have hza : z ≠ a := fun heq => hz (heq.symm ▸ ha)
  have hzb : z ≠ b := fun heq => hz (heq.symm ▸ hb)
  have hex : ∃ r : D, r ≠ x ∧ r ≠ y := by
    by_contra h
    push_neg at h
    have hc (v : D) : v = x ∨ v = y := by
      by_cases hv : v = x
      · exact Or.inl hv
      · exact Or.inr (h v hv)
    rcases hc a with hax | hay <;> rcases hc b with hbx | hby <;> rcases hc z with hzx | hzy <;> aesop
  obtain ⟨r, hrx, hry⟩ := hex
  have hfull := full_of_offDiagonal_and_third hid hω hrefl hno hxy hne hrx hry
  have habω : (a, b) ∈ ω := hfull.symm ▸ Set.mem_univ _
  exact hab (hno S hS hproper a ha b hb habω)

theorem primePairCertificate_of_no_proper_offDiagonal [Fintype D] [Nontrivial D]
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    {c : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c c B) (hfull : bridgeDiagonal B = Set.univ)
    (hno : NoProperOffDiagonalSubuniverse w (Prod.fst '' B)) :
    Nonempty (PrimePairCertificate c (Prod.fst '' B)) := by
  have hrefl (a : D) : (a, a) ∈ Prod.fst '' B := hB.left_projection.le (c.setoid.refl a)
  obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hB.left_projection
  have hne : p.1 ≠ p.2 := by
    intro heq
    have hrel : c.setoid.r p.1 p.2 := heq ▸ c.setoid.refl p.1
    exact hpnot hrel
  have hsmall := smallProper_of_no_proper_offDiagonal hw.1.1 hB.leftProjection_compatible hrefl hno
    ⟨p.1, p.2, hp, hne⟩
  exact primePairCertificate_of_small_full_bridge hw hk hsmall hB hfull

end ImpDichotomy.CSP.Relations
