import ImpDichotomy.CSP.CharacteristicStrength

/-!
# Finite friendship after a variable becomes stable

The last local-finiteness inference in Zhuk's proof of Theorem 9.6 uses
actual friendships at successive stages, rather than only their union.
An old friendship cannot first appear later. A new friend's parent was a
friend immediately before its birth, and cannot remain a friend at that
birth. Thus all children of any fixed parent that ever become friends
after stabilization have the same birth date. Finite birth prefixes make
each such family finite. Bounded strictly decreasing parent strengths
then make the whole all-time friend set finite.

These are literal temporal hypotheses. Their verification for T2/T3 is
separate from this finite combinatorial argument; no cover termination
or solution-preservation premise is introduced.
-/

namespace ImpDichotomy.CSP.Population.History

variable {X : Type} (H : History X)

def seenAfter (N : ℕ → X → Prop) (cutoff : ℕ) : Set X :=
  {y | ∃ t, cutoff ≤ t ∧ N t y}

/-- Once both the stabilized anchor and an old neighbor exist, temporal
friendship can only be lost until a new organism is born. -/
theorem temporal_friend_of_le {N : ℕ → X → Prop} {cutoff s t : ℕ} {y : X}
    (hold : ∀ u, cutoff ≤ u → ∀ z, H.birth z ≤ u → N (u+1) z → N u z)
    (hs : cutoff ≤ s) (hy : H.birth y ≤ s) (hst : s ≤ t) (ht : N t y) : N s y := by
  induction hst with
  | refl => exact ht
  | @step t hst ih => exact ih (hold t (hs.trans hst) y (hy.trans hst) ht)

theorem seenAfter_at_birth {N : ℕ → X → Prop} {cutoff : ℕ}
    (hborn : ∀ t y, N t y → H.birth y ≤ t)
    (hold : ∀ u, cutoff ≤ u → ∀ z, H.birth z ≤ u → N (u+1) z → N u z)
    {y : X} (hy : y ∈ seenAfter N cutoff) (hlate : cutoff < H.birth y) : N (H.birth y) y := by
  obtain ⟨t,_,ht⟩ := hy
  exact H.temporal_friend_of_le hold hlate.le le_rfl (hborn t y ht) ht

theorem seenAfter_parent {N : ℕ → X → Prop} {cutoff : ℕ}
    (hborn : ∀ t y, N t y → H.birth y ≤ t)
    (hold : ∀ u, cutoff ≤ u → ∀ z, H.birth z ≤ u → N (u+1) z → N u z)
    (hparent : ∀ y, cutoff < H.birth y → N (H.birth y) y → N (H.birth y-1) (H.parent y))
    {y : X} (hy : y ∈ seenAfter N cutoff) (hlate : cutoff < H.birth y) :
    H.parent y ∈ seenAfter N cutoff :=
  ⟨H.birth y-1,by omega,hparent y hlate (H.seenAfter_at_birth hborn hold hy hlate)⟩

/-- Two eventual friends with the same parent must be born simultaneously.
Otherwise the first birth permanently removed their parent friendship. -/
theorem seenAfter_siblings_birth_eq {N : ℕ → X → Prop} {cutoff : ℕ}
    (hborn : ∀ t y, N t y → H.birth y ≤ t)
    (hold : ∀ u, cutoff ≤ u → ∀ z, H.birth z ≤ u → N (u+1) z → N u z)
    (hparent : ∀ y, cutoff < H.birth y → N (H.birth y) y → N (H.birth y-1) (H.parent y))
    (hremove : ∀ y, cutoff < H.birth y → N (H.birth y) y → ¬N (H.birth y) (H.parent y))
    {y z : X} (hy : y ∈ seenAfter N cutoff) (hz : z ∈ seenAfter N cutoff)
    (hyborn : cutoff < H.birth y) (hzborn : cutoff < H.birth z)
    (hparentEq : H.parent y=H.parent z) : H.birth y=H.birth z := by
  have not_lt {a b : X} (ha : a ∈ seenAfter N cutoff) (hb : b ∈ seenAfter N cutoff)
      (haborn : cutoff < H.birth a) (hbborn : cutoff < H.birth b)
      (hp : H.parent a=H.parent b) : ¬H.birth a < H.birth b := by
    intro hab
    have haf := H.seenAfter_at_birth hborn hold ha haborn
    have hbf := H.seenAfter_at_birth hborn hold hb hbborn
    have hpf := hparent b hbborn hbf
    rw [← hp] at hpf
    have hpold : H.birth (H.parent a) ≤ H.birth a :=
      (H.parent_birth a (by omega)).le
    exact hremove a haborn haf
      (H.temporal_friend_of_le hold haborn.le hpold (by omega) hpf)
  exact le_antisymm (Nat.le_of_not_gt (not_lt hz hy hzborn hyborn hparentEq.symm))
    (Nat.le_of_not_gt (not_lt hy hz hyborn hzborn hparentEq))

theorem seenAfter_children_finite
    (hprefix : ∀ t, Set.Finite {y : X | H.birth y ≤ t})
    {N : ℕ → X → Prop} {cutoff : ℕ}
    (hborn : ∀ t y, N t y → H.birth y ≤ t)
    (hold : ∀ u, cutoff ≤ u → ∀ z, H.birth z ≤ u → N (u+1) z → N u z)
    (hparent : ∀ y, cutoff < H.birth y → N (H.birth y) y → N (H.birth y-1) (H.parent y))
    (hremove : ∀ y, cutoff < H.birth y → N (H.birth y) y → ¬N (H.birth y) (H.parent y))
    (p : X) : Set.Finite {y | y ∈ seenAfter N cutoff ∧ 0 < H.birth y ∧ H.parent y=p} := by
  classical
  let late : Set X := {y | y ∈ seenAfter N cutoff ∧ cutoff < H.birth y ∧ H.parent y=p}
  have hlate : late.Finite := by
    by_cases hne : late.Nonempty
    · obtain ⟨y,hy⟩ := hne
      apply (hprefix (H.birth y)).subset
      intro z hz
      exact (H.seenAfter_siblings_birth_eq hborn hold hparent hremove hz.1 hy.1 hz.2.1 hy.2.1
        (hz.2.2.trans hy.2.2.symm)).le
    · exact Set.finite_empty.subset (Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.Subset.refl _)
  apply ((hprefix cutoff).union hlate).subset
  rintro y ⟨hy,hypos,hyp⟩
  by_cases hyearly : H.birth y ≤ cutoff
  · exact Or.inl hyearly
  · exact Or.inr ⟨hy,by omega,hyp⟩

/-- The actual local-finiteness argument needed by source 9.6. -/
theorem seenAfter_finite
    (hprefix : ∀ t, Set.Finite {y : X | H.birth y ≤ t})
    (bound : ℕ) (hbound : ∀ y, H.strength y ≤ bound)
    {N : ℕ → X → Prop} {cutoff : ℕ}
    (hborn : ∀ t y, N t y → H.birth y ≤ t)
    (hold : ∀ u, cutoff ≤ u → ∀ z, H.birth z ≤ u → N (u+1) z → N u z)
    (hparent : ∀ y, cutoff < H.birth y → N (H.birth y) y → N (H.birth y-1) (H.parent y))
    (hremove : ∀ y, cutoff < H.birth y → N (H.birth y) y → ¬N (H.birth y) (H.parent y)) :
    (seenAfter N cutoff).Finite := by
  by_contra hinfinite
  have hinfinite : (seenAfter N cutoff).Infinite := hinfinite
  obtain ⟨anchor,hanchor⟩ := (hinfinite.diff (hprefix cutoff)).nonempty
  have hanchorlate : cutoff < H.birth anchor := by
    have hnot : ¬H.birth anchor ≤ cutoff := hanchor.2
    omega
  obtain ⟨p,_,hp⟩ := H.infinite_closed_set_has_infinite_children hprefix bound hbound
    (seenAfter N cutoff) hinfinite anchor (fun y hy hage =>
      H.seenAfter_parent hborn hold hparent hy (hanchorlate.trans hage))
  exact hp (H.seenAfter_children_finite hprefix hborn hold hparent hremove p)

theorem friends_finite_of_eventual_replacement
    (hprefix : ∀ t, Set.Finite {y : X | H.birth y ≤ t})
    (bound : ℕ) (hbound : ∀ y, H.strength y ≤ bound)
    (x : X) {N : ℕ → X → Prop} (cutoff : ℕ)
    (hborn : ∀ t y, N t y → H.birth y ≤ t)
    (hold : ∀ u, cutoff ≤ u → ∀ z, H.birth z ≤ u → N (u+1) z → N u z)
    (hparent : ∀ y, cutoff < H.birth y → N (H.birth y) y → N (H.birth y-1) (H.parent y))
    (hremove : ∀ y, cutoff < H.birth y → N (H.birth y) y → ¬N (H.birth y) (H.parent y))
    (hfriends : ∀ y, H.friend x y → H.birth y ≤ cutoff ∨ y ∈ seenAfter N cutoff) :
    Set.Finite {y | H.friend x y} :=
  ((hprefix cutoff).union (H.seenAfter_finite hprefix bound hbound hborn hold hparent hremove)).subset
    (fun y hy => hfriends y hy)

end ImpDichotomy.CSP.Population.History
