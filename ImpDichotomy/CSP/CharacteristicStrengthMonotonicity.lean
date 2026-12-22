import ImpDichotomy.CSP.CharacteristicStrength

/-!
# The actual bounded population strength never increases on an old name

Source characteristic comparison transports strict predecessor families
by inclusion. Their checked finite cardinalities therefore give a
nonincreasing natural score, without choosing an arbitrary linear
extension. This is the score needed by the oldest-nonstable scheduler.
-/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α]

theorem StrictStep.trans_le {mask : Set α → Set α}
    (hmask : ∀ S,UpwardClosed (mask S)) {p q r : Characteristic α}
    (hpq : StrictStep mask p q) (hqr : Step mask q r) : StrictStep mask p r :=
  ⟨hpq.1.trans hmask hqr,fun hrp => hpq.2 (hqr.trans hmask hrp)⟩

theorem strictPredecessors_subset_of_step {mask : Set α → Set α}
    (hmask : ∀ S,UpwardClosed (mask S)) {p q : Characteristic α}
    (hpq : Step mask p q) : strictPredecessors mask p⊆strictPredecessors mask q :=
  fun _ hrp => hrp.trans_le hmask hpq

theorem strength_mono [Finite α] {mask : Set α → Set α}
    (hmask : ∀ S,UpwardClosed (mask S)) {p q : Characteristic α}
    (hpq : Step mask p q) : strength mask p≤strength mask q :=
  Nat.add_le_add_right (Set.ncard_le_ncard (strictPredecessors_subset_of_step hmask hpq)) 1

end ImpDichotomy.CSP.CharacteristicOrder
