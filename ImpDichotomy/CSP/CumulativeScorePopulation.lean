import ImpDichotomy.CSP.CumulativeScoreStages

/-!
# The source population with friendship independent of score-version time

Every born characteristic version remains in the cumulative stages.
Friendship records an actual co-occurrence of the underlying physical
names at any earlier time, including before a later version was born.
Actual one-step parent transport proves the population's parent-friend
laws; no equality of old and new characteristics is needed for a common
physical variable to connect the history.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

theorem cumulativeEdge_parents (t : ℕ) (x y : T.Organism)
    (h : T.cumulativeEdge (t+1) x y) :
    T.cumulativeEdge t (T.cumulativeParent t x) (T.cumulativeParent t y) := by
  obtain ⟨hx,hy,s,hs,a,b,ha,hb,hax,hby,hedge⟩ := h
  refine ⟨T.cumulativeParent_mem t x hx,T.cumulativeParent_mem t y hy,?_⟩
  by_cases hst : s≤t
  · have hxold : x.val.1<(T.names t).bound := by
      rw [←hax]
      exact ((T.names s).lt_bound a).trans_le (T.bound_mono hst)
    have hyold : y.val.1<(T.names t).bound := by
      rw [←hby]
      exact ((T.names s).lt_bound b).trans_le (T.bound_mono hst)
    exact ⟨s,hst,a,b,ha,hb,hax.trans (T.cumulativeParent_name_of_old t x hxold).symm,
      hby.trans (T.cumulativeParent_name_of_old t y hyold).symm,hedge⟩
  · have hseq : s=t+1 := by omega
    subst s
    exact ⟨t,le_rfl,T.parent t a,T.parent t b,lt_of_lt_of_le ha (T.score_parent_le t a),
      lt_of_lt_of_le hb (T.score_parent_le t b),(T.cumulativeParent_name_at_next t x hx a hax).symm,
      (T.cumulativeParent_name_at_next t y hy b hby).symm,T.edge_parents t a b hedge⟩

noncomputable def cumulativePopulation : StagedPopulation T.Organism where
  current := T.cumulative
  current_finite := T.cumulative_finite
  appears := T.cumulative_appears
  parentAt := T.cumulativeParent
  parent_mem := T.cumulativeParent_mem
  parent_old := fun t x hx _ => T.cumulativeParent_old t x hx
  strength := fun x => x.val.2
  new_strength := T.cumulative_new_strength
  no_return := by
    intro s t x hst hx _
    change T.stagedPopulation.birth x≤s at hx
    exact hx.trans hst
  edge := T.cumulativeEdge
  edge_mem := fun _ _ _ h => ⟨h.1,h.2.1⟩
  edge_refl := T.cumulativeEdge_refl
  edge_symm := T.cumulativeEdge_symm
  edge_parents := T.cumulativeEdge_parents

theorem cumulative_birth_eq (x : T.Organism) :
    T.cumulativePopulation.birth x=T.stagedPopulation.birth x := by
  have hmem : T.stagedPopulation.birth x≤T.cumulativePopulation.birth x :=
    T.cumulativePopulation.mem_birth x
  have hle := T.cumulativePopulation.birth_le_of_mem
    (show x∈T.cumulativePopulation.current (T.stagedPopulation.birth x) from by
      change T.stagedPopulation.birth x≤T.stagedPopulation.birth x
      exact le_rfl)
  exact le_antisymm hle hmem

theorem cumulative_parent_eq (x : T.Organism) :
    T.cumulativePopulation.parent x=T.stagedPopulation.parent x := by
  by_cases hb : T.stagedPopulation.birth x=0
  · rw [StagedPopulation.parent,T.cumulative_birth_eq x,hb,if_pos rfl,
      StagedPopulation.parent,hb,if_pos rfl]
  · have hpos : 0<T.stagedPopulation.birth x := Nat.pos_of_ne_zero hb
    rw [T.cumulativePopulation.parent_of_pos (by rw [T.cumulative_birth_eq]; exact hpos),T.cumulative_birth_eq]
    change T.cumulativeParent (T.stagedPopulation.birth x-1) x=T.stagedPopulation.parent x
    rw [cumulativeParent,if_pos (Nat.sub_add_cancel (by omega : 1≤T.stagedPopulation.birth x)).symm]

noncomputable def cumulativeHistory : History T.Organism := T.cumulativePopulation.history

theorem cumulative_friend_iff (x y : T.Organism) :
    T.cumulativeHistory.friend x y ↔ ∃ s,T.physicalFriendBefore s x.val.1 y.val.1 := by
  constructor
  · rintro ⟨t,_,_,hphys⟩
    exact ⟨t,hphys⟩
  · rintro ⟨s,u,hu,a,b,ha,hb,hax,hby,hedge⟩
    let t := max s (max (T.stagedPopulation.birth x) (T.stagedPopulation.birth y))
    refine ⟨t,?_,?_,u,hu.trans (le_max_left _ _),a,b,ha,hb,hax,hby,hedge⟩
    · change T.stagedPopulation.birth x ≤ max s (max (T.stagedPopulation.birth x) (T.stagedPopulation.birth y))
      exact (le_max_left _ _).trans (le_max_right _ _)
    · change T.stagedPopulation.birth y ≤ max s (max (T.stagedPopulation.birth x) (T.stagedPopulation.birth y))
      exact (le_max_right _ _).trans (le_max_right _ _)

end ImpDichotomy.CSP.Population.NamedScoreStages
