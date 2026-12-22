import ImpDichotomy.CSP.CharacteristicStrength

/-!
# Removing a minimal coordinate congruence lowers the first characteristic

Every remaining or newly weakened congruence lies above an old one; those
arising above the removed minimal congruence lie strictly above it.  These
literal order facts force strict first-characteristic progress and hence
strictly smaller bounded population strength.  This is the finite order
step in source9.12; its actual T2/T1 table classification is separate.
-/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α]

theorem minimalMembers_familyLe [Finite α] {S T : Set α}
    (hnew : ∀ a ∈ T, ∃ b ∈ S, b ≤ a) : FamilyLe (minimalMembers T) (minimalMembers S) := by
  intro a ha
  obtain ⟨b, hb, hba⟩ := hnew a ha.1
  obtain ⟨c, hc, hcb⟩ := exists_minimalMember_below hb
  exact ⟨c, hc, hcb.trans hba⟩

theorem minimalMembers_strict_of_missing [Finite α] {S T : Set α} {q : α}
    (hq : q ∈ minimalMembers S) (hnew : ∀ a ∈ T, ∃ b ∈ S, b ≤ a) (hmissing : q ∉ T) :
    FamilyStrict (minimalMembers T) (minimalMembers S) := by
  refine ⟨minimalMembers_familyLe hnew, ?_⟩
  intro hback
  obtain ⟨b, hb, hbq⟩ := hback q hq
  obtain ⟨a, ha, hab⟩ := hnew b hb.1
  have hqa : q ≤ a := hq.2 a ha (hab.trans hbq)
  have hbEq : b = q := le_antisymm hbq (hqa.trans hab)
  exact hmissing (hbEq ▸ hb.1)

theorem missing_minimal_of_strict_refinement {S T : Set α} {q : α}
    (hq : q ∈ minimalMembers S)
    (hnew : ∀ a ∈ T, ∃ b ∈ S, b ≤ a ∧ (b = q → b ≠ a)) : q ∉ T := by
  intro hqT
  obtain ⟨b, hb, hbq, hstrict⟩ := hnew q hqT
  have hbEq : b = q := le_antisymm hbq (hq.2 b hb hbq)
  exact hstrict hbEq hbEq

theorem minimalMembers_strict_of_strict_refinement [Finite α] {S T : Set α} {q : α}
    (hq : q ∈ minimalMembers S)
    (hnew : ∀ a ∈ T, ∃ b ∈ S, b ≤ a ∧ (b = q → b ≠ a)) :
    FamilyStrict (minimalMembers T) (minimalMembers S) :=
  minimalMembers_strict_of_missing hq (fun a ha => by
    obtain ⟨b, hb, hba, _⟩ := hnew a ha
    exact ⟨b, hb, hba⟩) (missing_minimal_of_strict_refinement hq hnew)

theorem characteristic_strict_of_removed_minimal [Finite α]
    (mask : Set α → Set α) {S T : Set α} {q : α}
    (hq : q ∈ minimalMembers S)
    (hnew : ∀ a ∈ T, ∃ b ∈ S, b ≤ a ∧ (b = q → b ≠ a)) (U V : Set α) :
    StrictStep mask (minimalMembers T, U) (minimalMembers S, V) := by
  have hstrict := minimalMembers_strict_of_strict_refinement hq hnew
  exact ⟨Or.inl hstrict, fun hback => hstrict.2 hback.first_le⟩

theorem characteristic_strength_lt_of_removed_minimal [Finite α]
    (mask : Set α → Set α) (hmask : ∀ S, UpwardClosed (mask S)) {S T : Set α} {q : α}
    (hq : q ∈ minimalMembers S)
    (hnew : ∀ a ∈ T, ∃ b ∈ S, b ≤ a ∧ (b = q → b ≠ a)) (U V : Set α) :
    strength mask (minimalMembers T, U) < strength mask (minimalMembers S, V) :=
  strength_strict_mono hmask (characteristic_strict_of_removed_minimal mask hq hnew U V)

end ImpDichotomy.CSP.CharacteristicOrder
