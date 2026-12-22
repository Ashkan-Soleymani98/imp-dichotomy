import ImpDichotomy.CSP.CharacteristicRanks

/-!
# Actual ancestors and path projection for source8.29

Birth zero denotes the initial population.  Every later organism has an
actual older, stronger parent.  The two friendship hypotheses are exactly
the older-friend and same-birth clauses of source8.29.  Recursion on birth
constructs the closest ancestor already present at any given time; its
friendship and strength properties are proved rather than assumed.
-/

namespace ImpDichotomy.CSP.Population

structure History (X : Type) where
  birth : X → ℕ
  parent : X → X
  strength : X → ℕ
  parent_birth : ∀ x, 0 < birth x → birth (parent x) < birth x
  parent_strength : ∀ x, 0 < birth x → strength x < strength (parent x)
  friend : X → X → Prop
  friend_refl : ∀ x, friend x x
  friend_symm : ∀ {x y}, friend x y → friend y x
  older_friend : ∀ {x y}, birth y < birth x → friend x y → friend (parent x) y
  peers_friend : ∀ {x y}, 0 < birth x → birth x = birth y → friend x y → friend (parent x) (parent y)

namespace History

variable {X : Type} (H : History X)

def ancestorAt (t : ℕ) (x : X) : X :=
  if _h : H.birth x ≤ t then x else ancestorAt t (H.parent x)
termination_by H.birth x
decreasing_by exact H.parent_birth x (by omega)

theorem ancestorAt_of_le (t : ℕ) (x : X) (h : H.birth x ≤ t) : H.ancestorAt t x = x := by
  rw [ancestorAt, dif_pos h]

theorem ancestorAt_of_gt (t : ℕ) (x : X) (h : t < H.birth x) :
    H.ancestorAt t x = H.ancestorAt t (H.parent x) := by
  rw [ancestorAt, dif_neg (by omega : ¬ H.birth x ≤ t)]

theorem birth_ancestorAt_le (t : ℕ) (x : X) : H.birth (H.ancestorAt t x) ≤ t := by
  by_cases hx : H.birth x ≤ t
  · rwa [H.ancestorAt_of_le t x hx]
  · rw [H.ancestorAt_of_gt t x (by omega)]
    exact birth_ancestorAt_le t (H.parent x)
termination_by H.birth x
decreasing_by exact H.parent_birth x (by omega)

theorem strength_ancestorAt_ge (t : ℕ) (x : X) : H.strength x ≤ H.strength (H.ancestorAt t x) := by
  by_cases hx : H.birth x ≤ t
  · rw [H.ancestorAt_of_le t x hx]
  · rw [H.ancestorAt_of_gt t x (by omega)]
    exact (H.parent_strength x (by omega)).le.trans (strength_ancestorAt_ge t (H.parent x))
termination_by H.birth x
decreasing_by exact H.parent_birth x (by omega)

theorem strength_ancestorAt_gt (t : ℕ) (x : X) (hx : t < H.birth x) :
    H.strength x < H.strength (H.ancestorAt t x) := by
  rw [H.ancestorAt_of_gt t x hx]
  exact (H.parent_strength x (by omega)).trans_le (H.strength_ancestorAt_ge t (H.parent x))

theorem ancestorAt_comp (s t : ℕ) (hst : s ≤ t) (x : X) :
    H.ancestorAt s (H.ancestorAt t x) = H.ancestorAt s x := by
  by_cases hx : H.birth x ≤ t
  · rw [H.ancestorAt_of_le t x hx]
  · rw [H.ancestorAt_of_gt t x (by omega), ancestorAt_comp s t hst (H.parent x),
      H.ancestorAt_of_gt s x (by omega)]
termination_by H.birth x
decreasing_by exact H.parent_birth x (by omega)

theorem ancestorAt_before_birth (x : X) (hx : 0 < H.birth x) :
    H.ancestorAt (H.birth x - 1) x = H.parent x := by
  rw [H.ancestorAt_of_gt _ x (by omega)]
  exact H.ancestorAt_of_le _ _ (by have := H.parent_birth x hx; omega)

theorem friend_ancestorAt (t : ℕ) {x y : X} (hxy : H.friend x y) :
    H.friend (H.ancestorAt t x) (H.ancestorAt t y) := by
  by_cases hboth : max (H.birth x) (H.birth y) ≤ t
  · rw [H.ancestorAt_of_le t x (le_max_left _ _ |>.trans hboth),
      H.ancestorAt_of_le t y (le_max_right _ _ |>.trans hboth)]
    exact hxy
  · rcases lt_trichotomy (H.birth x) (H.birth y) with hlt | heq | hgt
    · have hy : t < H.birth y := by omega
      rw [H.ancestorAt_of_gt t y hy]
      exact friend_ancestorAt t (H.friend_symm (H.older_friend hlt (H.friend_symm hxy)))
    · have hx : t < H.birth x := by omega
      have hy : t < H.birth y := by omega
      rw [H.ancestorAt_of_gt t x hx, H.ancestorAt_of_gt t y hy]
      exact friend_ancestorAt t (H.peers_friend (by omega) heq hxy)
    · have hx : t < H.birth x := by omega
      rw [H.ancestorAt_of_gt t x hx]
      exact friend_ancestorAt t (H.older_friend hgt hxy)
termination_by max (H.birth x) (H.birth y)
decreasing_by
  all_goals
    have hxparent := H.parent_birth x
    have hyparent := H.parent_birth y
    omega

def aboveFriend (s : ℕ) (x y : X) : Prop :=
  H.friend x y ∧ s < H.strength x ∧ s < H.strength y

def ReachableAbove (s : ℕ) (x y : X) : Prop :=
  s < H.strength x ∧ Relation.ReflTransGen (H.aboveFriend s) x y

theorem ReachableAbove.refl {s : ℕ} {x : X} (hx : s < H.strength x) : H.ReachableAbove s x x :=
  ⟨hx, Relation.ReflTransGen.refl⟩

theorem ReachableAbove.right_strength {s : ℕ} {x y : X} (hxy : H.ReachableAbove s x y) :
    s < H.strength y := by
  obtain ⟨hx, hpath⟩ := hxy
  induction hpath with
  | refl => exact hx
  | tail _ hab _ => exact hab.2.2

theorem ReachableAbove.trans {s : ℕ} {x y z : X}
    (hxy : H.ReachableAbove s x y) (hyz : H.ReachableAbove s y z) : H.ReachableAbove s x z :=
  ⟨hxy.1, hxy.2.trans hyz.2⟩

theorem ReachableAbove.symm {s : ℕ} {x y : X} (hxy : H.ReachableAbove s x y) :
    H.ReachableAbove s y x := by
  refine ⟨hxy.right_strength, ?_⟩
  have reverse : ∀ {a b : X}, Relation.ReflTransGen (H.aboveFriend s) a b →
      Relation.ReflTransGen (H.aboveFriend s) b a := by
    intro a b hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
        exact (Relation.ReflTransGen.single ⟨H.friend_symm huv.1, huv.2.2, huv.2.1⟩).trans ih
  exact reverse hxy.2

theorem ReachableAbove.ancestorAt {s : ℕ} {x y : X} (hxy : H.ReachableAbove s x y) (t : ℕ) :
    H.ReachableAbove s (H.ancestorAt t x) (H.ancestorAt t y) := by
  obtain ⟨hx, hpath⟩ := hxy
  refine ⟨hx.trans_le (H.strength_ancestorAt_ge t x), ?_⟩
  clear hx
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
      exact ih.tail ⟨H.friend_ancestorAt t huv.1,
        huv.2.1.trans_le (H.strength_ancestorAt_ge t u),
        huv.2.2.trans_le (H.strength_ancestorAt_ge t v)⟩

/-- The exact path-to-parent observation used in source8.29's finite
stronger-component argument. -/
theorem ReachableAbove.parent_of_older {s : ℕ} {x y : X}
    (hxy : H.ReachableAbove s x y) (hbirth : H.birth x < H.birth y) :
    H.ReachableAbove s x (H.parent y) := by
  have h := ReachableAbove.ancestorAt H hxy (H.birth y - 1)
  rw [H.ancestorAt_of_le _ x (by omega), H.ancestorAt_before_birth y (by omega)] at h
  exact h

end History
end ImpDichotomy.CSP.Population
