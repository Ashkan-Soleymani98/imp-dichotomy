import ImpDichotomy.CSP.OptimalBetweenDiagonals

/-!
# Two-sided endpoint-fork behavior under actual relation composition

Exact forks identify the two quotient tests on any two related pairs.
Strict growth propagates through an exact neighbor, while subdirectness
retains growth already at an outer endpoint.  These facts prove all four
composition cases in Zhuk Theorem 8.22, including strict growth at both
ends whenever either input bridge has strict growth.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E F : Type} {k : ℕ}
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E} {tF : (Fin k → F) → F}
    {c : OperationCongruence tD} {d : OperationCongruence tE} {e : OperationCongruence tF}

def RelationForkExact (c : OperationCongruence tD) (d : OperationCongruence tE)
    (R : Set (D × E)) : Prop :=
  binaryLeftFork R = congruencePairs c ∧ binaryRightFork R = congruencePairs d

def RelationForkExpanded (c : OperationCongruence tD) (d : OperationCongruence tE)
    (R : Set (D × E)) : Prop :=
  congruencePairs c ⊂ binaryLeftFork R ∧ congruencePairs d ⊂ binaryRightFork R

def CongruenceStableRelation (c : OperationCongruence tD) (d : OperationCongruence tE)
    (R : Set (D × E)) : Prop :=
  (∀ a b a', c.setoid.r a a' → (a, b) ∈ R → (a', b) ∈ R) ∧
  (∀ a b b', d.setoid.r b b' → (a, b) ∈ R → (a, b') ∈ R)

theorem IsBridge.diagonalStable {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    CongruenceStableRelation c d (bridgeDiagonal B) := by
  constructor
  · intro a b a' haa' hab
    exact hB.left_stable _ _ _ _ _ _ haa' haa' hab
  · intro a b b' hbb' hab
    exact hB.right_stable _ _ _ _ _ _ hbb' hbb' hab

theorem stable_subdirect_leftFork {R : Set (D × E)}
    (hstable : CongruenceStableRelation c d R) (hsub : Algebra.IsSubdirect R) :
    congruencePairs c ⊆ binaryLeftFork R := by
  rintro ⟨a, a'⟩ haa'
  obtain ⟨b, hab⟩ := hsub.1 a
  exact ⟨b, hab, hstable.1 a b a' haa' hab⟩

theorem stable_subdirect_rightFork {R : Set (D × E)}
    (hstable : CongruenceStableRelation c d R) (hsub : Algebra.IsSubdirect R) :
    congruencePairs d ⊆ binaryRightFork R := by
  rintro ⟨b, b'⟩ hbb'
  obtain ⟨a, hab⟩ := hsub.2 b
  exact ⟨a, hab, hstable.2 a b b' hbb' hab⟩

theorem exact_relation_reflects {R : Set (D × E)}
    (hstable : CongruenceStableRelation c d R) (hexact : RelationForkExact c d R)
    {a a' : D} {b b' : E} (hab : (a, b) ∈ R) (ha'b' : (a', b') ∈ R) :
    c.setoid.r a a' ↔ d.setoid.r b b' := by
  constructor
  · intro hc
    have hcommon := hstable.1 a b a' hc hab
    have hm : (b, b') ∈ binaryRightFork R := ⟨a', hcommon, ha'b'⟩
    exact (Eq.to_iff (congrArg (fun S => (b, b') ∈ S) hexact.2)).mp hm
  · intro hd
    have hcommon := hstable.2 a b b' hd hab
    have hm : (a, a') ∈ binaryLeftFork R := ⟨b', hcommon, ha'b'⟩
    exact (Eq.to_iff (congrArg (fun S => (a, a') ∈ S) hexact.1)).mp hm

theorem binaryLeftFork_comp_contains_left {R : Set (D × E)} {S : Set (E × F)}
    (hS : Algebra.IsSubdirect S) : binaryLeftFork R ⊆ binaryLeftFork (relationCompose R S) := by
  rintro ⟨a, a'⟩ ⟨b, hab, ha'b⟩
  obtain ⟨z, hbz⟩ := hS.1 b
  exact ⟨z, ⟨b, hab, hbz⟩, ⟨b, ha'b, hbz⟩⟩

theorem binaryRightFork_comp_contains_right {R : Set (D × E)} {S : Set (E × F)}
    (hR : Algebra.IsSubdirect R) : binaryRightFork S ⊆ binaryRightFork (relationCompose R S) := by
  rintro ⟨z, z'⟩ ⟨b, hbz, hbz'⟩
  obtain ⟨a, hab⟩ := hR.2 b
  exact ⟨a, ⟨b, hab, hbz⟩, ⟨b, hab, hbz'⟩⟩

theorem exact_comp_exact {R : Set (D × E)} {S : Set (E × F)}
    (hR : Algebra.IsSubdirect R) (hS : Algebra.IsSubdirect S)
    (hstableR : CongruenceStableRelation c d R) (hstableS : CongruenceStableRelation d e S)
    (hRe : RelationForkExact c d R) (hSe : RelationForkExact d e S) :
    RelationForkExact c e (relationCompose R S) := by
  constructor
  · apply Set.Subset.antisymm
    · rintro ⟨a, a'⟩ ⟨z, ⟨b, hab, hbz⟩, ⟨b', ha'b', hb'z⟩⟩
      have hd : d.setoid.r b b' :=
        (Eq.to_iff (congrArg (fun T => (b, b') ∈ T) hSe.1)).mp ⟨z, hbz, hb'z⟩
      exact (exact_relation_reflects hstableR hRe hab ha'b').mpr hd
    · exact (stable_subdirect_leftFork hstableR hR).trans (binaryLeftFork_comp_contains_left hS)
  · apply Set.Subset.antisymm
    · rintro ⟨z, z'⟩ ⟨a, ⟨b, hab, hbz⟩, ⟨b', hab', hb'z'⟩⟩
      have hd : d.setoid.r b b' :=
        (Eq.to_iff (congrArg (fun T => (b, b') ∈ T) hRe.2)).mp ⟨a, hab, hab'⟩
      exact (exact_relation_reflects hstableS hSe hbz hb'z').mp hd
    · exact (stable_subdirect_rightFork hstableS hS).trans (binaryRightFork_comp_contains_right hR)

theorem expanded_comp_exact {R : Set (D × E)} {S : Set (E × F)}
    (hR : Algebra.IsSubdirect R) (hS : Algebra.IsSubdirect S)
    (hstableS : CongruenceStableRelation d e S)
    (hRx : RelationForkExpanded c d R) (hSe : RelationForkExact d e S) :
    RelationForkExpanded c e (relationCompose R S) := by
  refine ⟨hRx.1.trans_le (binaryLeftFork_comp_contains_left hS), ?_⟩
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨(stable_subdirect_rightFork hstableS hS).trans (binaryRightFork_comp_contains_right hR), ?_⟩
  obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hRx.2
  obtain ⟨a, hab, hab'⟩ := hp
  obtain ⟨z, hbz⟩ := hS.1 p.1
  obtain ⟨z', hb'z'⟩ := hS.1 p.2
  have hm : (z, z') ∈ binaryRightFork (relationCompose R S) :=
    ⟨a, ⟨p.1, hab, hbz⟩, ⟨p.2, hab', hb'z'⟩⟩
  intro heq
  have he : e.setoid.r z z' := (Eq.to_iff (congrArg (fun T => (z, z') ∈ T) heq)).mpr hm
  exact hpnot ((exact_relation_reflects hstableS hSe hbz hb'z').mpr he)

theorem exact_comp_expanded {R : Set (D × E)} {S : Set (E × F)}
    (hR : Algebra.IsSubdirect R) (hS : Algebra.IsSubdirect S)
    (hstableR : CongruenceStableRelation c d R)
    (hRe : RelationForkExact c d R) (hSx : RelationForkExpanded d e S) :
    RelationForkExpanded c e (relationCompose R S) := by
  refine ⟨?_, hSx.2.trans_le (binaryRightFork_comp_contains_right hR)⟩
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨(stable_subdirect_leftFork hstableR hR).trans (binaryLeftFork_comp_contains_left hS), ?_⟩
  obtain ⟨p, hp, hpnot⟩ := Set.exists_of_ssubset hSx.1
  obtain ⟨z, hbz, hb'z⟩ := hp
  obtain ⟨a, hab⟩ := hR.2 p.1
  obtain ⟨a', ha'b'⟩ := hR.2 p.2
  have hm : (a, a') ∈ binaryLeftFork (relationCompose R S) :=
    ⟨z, ⟨p.1, hab, hbz⟩, ⟨p.2, ha'b', hb'z⟩⟩
  intro heq
  have hc : c.setoid.r a a' := (Eq.to_iff (congrArg (fun T => (a, a') ∈ T) heq)).mpr hm
  exact hpnot ((exact_relation_reflects hstableR hRe hab ha'b').mp hc)

theorem expanded_comp_expanded {R : Set (D × E)} {S : Set (E × F)}
    (hR : Algebra.IsSubdirect R) (hS : Algebra.IsSubdirect S)
    (hRx : RelationForkExpanded c d R) (hSx : RelationForkExpanded d e S) :
    RelationForkExpanded c e (relationCompose R S) :=
  ⟨hRx.1.trans_le (binaryLeftFork_comp_contains_left hS),
    hSx.2.trans_le (binaryRightFork_comp_contains_right hR)⟩

theorem IsBridge.compose_fork_dichotomy
    {B : Set ((D × D) × (E × E))} {C : Set ((E × E) × (F × F))}
    (hB : IsBridge c d B) (hC : IsBridge d e C)
    (hBD : BridgeForkExact c d B ∨ BridgeForkExpanded c d B)
    (hCD : BridgeForkExact d e C ∨ BridgeForkExpanded d e C) :
    BridgeForkExact c e (relationCompose B C) ∨ BridgeForkExpanded c e (relationCompose B C) := by
  change RelationForkExact c e (bridgeDiagonal (relationCompose B C)) ∨
    RelationForkExpanded c e (bridgeDiagonal (relationCompose B C))
  rw [bridgeDiagonal_compose hB hC]
  rcases hBD with hBe | hBx <;> rcases hCD with hCe | hCx
  · exact Or.inl (exact_comp_exact hB.diagonal_subdirect hC.diagonal_subdirect
      hB.diagonalStable hC.diagonalStable hBe hCe)
  · exact Or.inr (exact_comp_expanded hB.diagonal_subdirect hC.diagonal_subdirect hB.diagonalStable hBe hCx)
  · exact Or.inr (expanded_comp_exact hB.diagonal_subdirect hC.diagonal_subdirect hC.diagonalStable hBx hCe)
  · exact Or.inr (expanded_comp_expanded hB.diagonal_subdirect hC.diagonal_subdirect hBx hCx)

/-- Strict growth in either input survives at both outer endpoints. -/
theorem IsBridge.compose_fork_expanded_left
    {B : Set ((D × D) × (E × E))} {C : Set ((E × E) × (F × F))}
    (hB : IsBridge c d B) (hC : IsBridge d e C)
    (hBx : BridgeForkExpanded c d B) (hCD : BridgeForkExact d e C ∨ BridgeForkExpanded d e C) :
    BridgeForkExpanded c e (relationCompose B C) := by
  change RelationForkExpanded c e (bridgeDiagonal (relationCompose B C))
  rw [bridgeDiagonal_compose hB hC]
  rcases hCD with hCe | hCx
  · exact expanded_comp_exact hB.diagonal_subdirect hC.diagonal_subdirect hC.diagonalStable hBx hCe
  · exact expanded_comp_expanded hB.diagonal_subdirect hC.diagonal_subdirect hBx hCx

theorem IsBridge.compose_fork_expanded_right
    {B : Set ((D × D) × (E × E))} {C : Set ((E × E) × (F × F))}
    (hB : IsBridge c d B) (hC : IsBridge d e C)
    (hBD : BridgeForkExact c d B ∨ BridgeForkExpanded c d B) (hCx : BridgeForkExpanded d e C) :
    BridgeForkExpanded c e (relationCompose B C) := by
  change RelationForkExpanded c e (bridgeDiagonal (relationCompose B C))
  rw [bridgeDiagonal_compose hB hC]
  rcases hBD with hBe | hBx
  · exact exact_comp_expanded hB.diagonal_subdirect hC.diagonal_subdirect hB.diagonalStable hBe hCx
  · exact expanded_comp_expanded hB.diagonal_subdirect hC.diagonal_subdirect hBx hCx

end ImpDichotomy.CSP.Relations
