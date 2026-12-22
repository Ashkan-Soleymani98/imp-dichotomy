import ImpDichotomy.CSP.PopulationColonies

/-!
# Bounded positive strength from the actual characteristic order

Strict predecessors increase under the source characteristic comparison.
Their finite cardinality plus one is therefore a positive bounded
strength, with each strictly smaller child weaker than its parent.  This
is the order-to-population direction required by source9.6 and8.29.
-/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α]

def strictPredecessors (mask : Set α → Set α) (p : Characteristic α) : Set (Characteristic α) :=
  {q | StrictStep mask q p}

theorem strictPredecessors_strict_subset {mask : Set α → Set α}
    (hmask : ∀ S, UpwardClosed (mask S)) {p q : Characteristic α} (hpq : StrictStep mask p q) :
    strictPredecessors mask p ⊂ strictPredecessors mask q := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ hrp => hrp.trans hmask hpq, ?_⟩
  intro heq
  have hpp : p ∈ strictPredecessors mask p :=
    (Eq.to_iff (congrArg (fun S => p ∈ S) heq)).mpr hpq
  exact StrictStep.irrefl mask p hpp

noncomputable def strength [Finite α] (mask : Set α → Set α) (p : Characteristic α) : ℕ :=
  (strictPredecessors mask p).ncard + 1

theorem strength_pos [Finite α] (mask : Set α → Set α) (p : Characteristic α) :
    0 < strength mask p := Nat.succ_pos _

theorem strength_le [Finite α] (mask : Set α → Set α) (p : Characteristic α) :
    strength mask p ≤ Nat.card (Characteristic α) + 1 := by
  have h := Set.ncard_le_ncard (Set.subset_univ (strictPredecessors mask p))
  rw [Set.ncard_univ] at h
  exact Nat.add_le_add_right h 1

theorem strength_strict_mono [Finite α] {mask : Set α → Set α}
    (hmask : ∀ S, UpwardClosed (mask S)) {p q : Characteristic α} (hpq : StrictStep mask p q) :
    strength mask p < strength mask q :=
  Nat.add_lt_add_right (Set.ncard_lt_ncard (strictPredecessors_strict_subset hmask hpq)) 1

end ImpDichotomy.CSP.CharacteristicOrder

namespace ImpDichotomy.CSP.Population.History

open CharacteristicOrder

variable {X α : Type} [PartialOrder α] [Finite α]

noncomputable def ofCharacteristics (mask : Set α → Set α) (hmask : ∀ S, UpwardClosed (mask S))
    (birth : X → ℕ) (parent : X → X) (characteristic : X → Characteristic α)
    (friend : X → X → Prop)
    (hbirth : ∀ x, 0 < birth x → birth (parent x) < birth x)
    (hstep : ∀ x, 0 < birth x → StrictStep mask (characteristic x) (characteristic (parent x)))
    (hrefl : ∀ x, friend x x) (hsymm : ∀ {x y}, friend x y → friend y x)
    (holder : ∀ {x y}, birth y < birth x → friend x y → friend (parent x) y)
    (hpeers : ∀ {x y}, 0 < birth x → birth x = birth y → friend x y → friend (parent x) (parent y)) :
    History X where
  birth := birth
  parent := parent
  strength := fun x => CharacteristicOrder.strength mask (characteristic x)
  parent_birth := hbirth
  parent_strength := fun x hx => strength_strict_mono hmask (hstep x hx)
  friend := friend
  friend_refl := hrefl
  friend_symm := hsymm
  older_friend := holder
  peers_friend := hpeers

end ImpDichotomy.CSP.Population.History
