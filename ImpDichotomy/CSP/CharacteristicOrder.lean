import ImpDichotomy.CSP.SplitRestrictedMerging

/-!
# The source characteristic comparison is transitive

Families are compared by downward refinement, as in source 9.2.  Removing
an upward-closed optimal-congruence region preserves that comparison.
This proves the three-case secondary comparison and the exact
lexicographic characteristic comparison transitive (source 9.10).
Antichains turn the family preorder into a genuine partial comparison.
-/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α]

def FamilyLe (S T : Set α) : Prop := ∀ a ∈ S, ∃ b ∈ T, b ≤ a

def FamilyStrict (S T : Set α) : Prop := FamilyLe S T ∧ ¬FamilyLe T S

theorem FamilyLe.refl (S : Set α) : FamilyLe S S := fun a ha => ⟨a, ha, le_rfl⟩

theorem FamilyLe.trans {S T U : Set α} (hST : FamilyLe S T) (hTU : FamilyLe T U) : FamilyLe S U := by
  intro a ha
  obtain ⟨b, hb, hba⟩ := hST a ha
  obtain ⟨c, hc, hcb⟩ := hTU b hb
  exact ⟨c, hc, hcb.trans hba⟩

theorem FamilyStrict.irrefl (S : Set α) : ¬FamilyStrict S S := fun h => h.2 (FamilyLe.refl S)

theorem FamilyStrict.trans_le {S T U : Set α} (hST : FamilyStrict S T) (hTU : FamilyLe T U) :
    FamilyStrict S U :=
  ⟨hST.1.trans hTU, fun hUS => hST.2 (hTU.trans hUS)⟩

theorem FamilyLe.trans_strict {S T U : Set α} (hST : FamilyLe S T) (hTU : FamilyStrict T U) :
    FamilyStrict S U :=
  ⟨hST.trans hTU.1, fun hUS => hTU.2 (hUS.trans hST)⟩

theorem FamilyStrict.trans {S T U : Set α} (hST : FamilyStrict S T) (hTU : FamilyStrict T U) :
    FamilyStrict S U := hST.trans_le hTU.1

def InclusionAntichain (S : Set α) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≤ b → a = b

theorem FamilyLe.antisymm_of_antichains {S T : Set α}
    (hS : InclusionAntichain S) (hT : InclusionAntichain T)
    (hST : FamilyLe S T) (hTS : FamilyLe T S) : S = T := by
  apply Set.Subset.antisymm
  · intro a ha
    obtain ⟨b, hb, hba⟩ := hST a ha
    obtain ⟨a', ha', ha'b⟩ := hTS b hb
    have heq := hS a' ha' a ha (ha'b.trans hba)
    have hab : a ≤ b := heq ▸ ha'b
    exact (le_antisymm hab hba).symm ▸ hb
  · intro b hb
    obtain ⟨a, ha, hab⟩ := hTS b hb
    obtain ⟨b', hb', hb'a⟩ := hST a ha
    have heq := hT b' hb' b hb (hb'a.trans hab)
    have hba : b ≤ a := heq ▸ hb'a
    exact (le_antisymm hba hab).symm ▸ ha

def UpwardClosed (U : Set α) : Prop := ∀ a ∈ U, ∀ b, a ≤ b → b ∈ U

theorem FamilyLe.diff_upwardClosed {S T U : Set α} (hU : UpwardClosed U) (hST : FamilyLe S T) :
    FamilyLe (S \ U) (T \ U) := by
  rintro a ⟨haS, haU⟩
  obtain ⟨b, hb, hba⟩ := hST a haS
  exact ⟨b, ⟨hb, fun hbU => haU (hU b hbU a hba)⟩, hba⟩

def Secondary (U S T : Set α) : Prop :=
  FamilyLe S T ∨ (¬FamilyLe S T ∧ ¬FamilyLe T S ∧ FamilyStrict (S \ U) (T \ U))

theorem secondary_iff {U S T : Set α} (hU : UpwardClosed U) :
    Secondary U S T ↔ FamilyLe S T ∨ FamilyStrict (S \ U) (T \ U) := by
  constructor
  · rintro (hle | ⟨_, _, hstrict⟩)
    · exact Or.inl hle
    · exact Or.inr hstrict
  · rintro (hle | hstrict)
    · exact Or.inl hle
    · by_cases hle : FamilyLe S T
      · exact Or.inl hle
      · exact Or.inr ⟨hle, fun hback => hstrict.2 (hback.diff_upwardClosed hU), hstrict⟩

theorem Secondary.refl (U S : Set α) : Secondary U S S := Or.inl (FamilyLe.refl S)

theorem Secondary.trans {U S T V : Set α} (hU : UpwardClosed U)
    (hST : Secondary U S T) (hTV : Secondary U T V) : Secondary U S V := by
  apply (secondary_iff hU).mpr
  rcases (secondary_iff hU).mp hST with hST | hST <;>
    rcases (secondary_iff hU).mp hTV with hTV | hTV
  · exact Or.inl (hST.trans hTV)
  · exact Or.inr ((hST.diff_upwardClosed hU).trans_strict hTV)
  · exact Or.inr (hST.trans_le (hTV.diff_upwardClosed hU))
  · exact Or.inr (hST.trans hTV)

abbrev Characteristic (α : Type) := Set α × Set α

/-- The three displayed cases of source 9.10, retaining the source's
incomparability tests in the third case. -/
def Step (mask : Set α → Set α) (p q : Characteristic α) : Prop :=
  FamilyStrict p.1 q.1 ∨ (p.1 = q.1 ∧ Secondary (mask p.1) p.2 q.2)

theorem Step.first_le {mask : Set α → Set α} {p q : Characteristic α} (hpq : Step mask p q) :
    FamilyLe p.1 q.1 := by
  rcases hpq with hstrict | ⟨heq, _⟩
  · exact hstrict.1
  · exact heq ▸ FamilyLe.refl p.1

theorem Step.refl (mask : Set α → Set α) (p : Characteristic α) : Step mask p p :=
  Or.inr ⟨rfl, Secondary.refl _ _⟩

/-- Source Lemma 9.10; only the proved upward closure of the actual optimal
region is required of its displayed mask. -/
theorem Step.trans {mask : Set α → Set α} (hmask : ∀ S, UpwardClosed (mask S))
    {p q r : Characteristic α} (hpq : Step mask p q) (hqr : Step mask q r) : Step mask p r := by
  rcases hpq with hpq | ⟨hpq, hsecond⟩
  · exact Or.inl (hpq.trans_le hqr.first_le)
  · rcases hqr with hqr | ⟨hqr, hsecond'⟩
    · exact Or.inl (hpq.symm ▸ hqr)
    · refine Or.inr ⟨hpq.trans hqr, ?_⟩
      have hsecond'' : Secondary (mask p.1) q.2 r.2 := hpq.symm ▸ hsecond'
      exact hsecond.trans (hmask p.1) hsecond''

end ImpDichotomy.CSP.CharacteristicOrder
