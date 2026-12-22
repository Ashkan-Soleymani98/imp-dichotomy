import ImpDichotomy.CSP.StagedPopulationHistory

/-!
# The complete population contradiction from actual finite stages

No-return proves that a newly appearing organism is born at that step.
Unbounded actual new appearances therefore make the organism type
infinite. The actual preceding-stage map derives temporal old-friendship
and birth-parent-friendship laws. Only eventual parent/child separation,
the local source-9.12/9.14 property after stabilization, remains as a
trace-specific friendship condition. The proved source-8.29 theorem then
contradicts connected finite stages with actual consecutive overlap.
-/

namespace ImpDichotomy.CSP.Population.StagedPopulation

variable {X : Type} (T : StagedPopulation X)

theorem birth_eq_succ_of_new {t : ℕ} {x : X}
    (hx : x∈T.current (t+1)) (hnew : x∉T.current t) : T.birth x=t+1 := by
  have hle := T.birth_le_of_mem hx
  have hnot : ¬T.birth x≤t := fun hb => hnew (T.no_return _ _ x hb (T.mem_birth x) hx)
  omega

theorem infinite_of_unbounded_new
    (hnew : ∀ cutoff,∃ t,cutoff≤t ∧ (T.current (t+1)\T.current t).Nonempty) :
    Set.Infinite (Set.univ : Set X) := by
  intro hfinite
  obtain ⟨cutoff,hcutoff⟩ := (hfinite.image T.birth).bddAbove
  obtain ⟨t,ht,x,hxn,hxo⟩ := hnew cutoff
  have hb := T.birth_eq_succ_of_new hxn hxo
  have hbound : T.birth x≤cutoff := hcutoff ⟨x,Set.mem_univ _,rfl⟩
  omega

theorem temporal_old_friend {x y : X} {cutoff u : ℕ}
    (hx : T.birth x≤cutoff) (hcut : cutoff≤u) (hy : T.birth y≤u)
    (hedge : T.edge (u+1) x y) : T.edge u x y := by
  obtain ⟨hxn,hyn⟩ := T.edge_mem _ _ _ hedge
  have hxm := T.mem_between (T.mem_birth x) (hx.trans hcut) (Nat.le_succ u) hxn
  have hym := T.mem_between (T.mem_birth y) hy (Nat.le_succ u) hyn
  exact T.edge_of_le hxm hym (Nat.le_succ u) hedge

theorem born_friend_parent {x y : X} {cutoff : ℕ}
    (hx : T.birth x≤cutoff) (hy : cutoff<T.birth y)
    (hedge : T.edge (T.birth y) x y) : T.edge (T.birth y-1) x (T.parent y) := by
  have hypos : 0<T.birth y := by omega
  have hn : T.birth y-1+1=T.birth y := Nat.sub_add_cancel (by omega)
  have hedgeNext : T.edge (T.birth y-1+1) x y := hn.symm ▸ hedge
  obtain ⟨hxn,_⟩ := T.edge_mem _ _ _ hedgeNext
  have hxm := T.mem_between (T.mem_birth x) (show T.birth x≤T.birth y-1 by omega)
    (Nat.le_succ _) hxn
  have hprev := T.edge_parents _ _ _ hedgeNext
  rw [T.parent_old _ x hxm hxn] at hprev
  rwa [T.parent_of_pos hypos]

theorem friend_before_or_after (cutoff : ℕ) {x y : X} (hfriend : T.friend x y) :
    T.birth y≤cutoff ∨ y∈History.seenAfter (fun t y => T.edge t x y) cutoff := by
  obtain ⟨t,ht⟩ := hfriend
  by_cases htime : t≤cutoff
  · exact Or.inl ((T.birth_le_of_mem (T.edge_mem _ _ _ ht).2).trans htime)
  · exact Or.inr ⟨t,by omega,ht⟩

theorem false_of_unbounded_separated_connected_stages
    (hnew : ∀ cutoff,∃ t,cutoff≤t ∧ (T.current (t+1)\T.current t).Nonempty)
    (bound : ℕ) (hbound : ∀ x,T.strength x≤bound) (hpositive : ∀ x,0<T.strength x)
    (cutoff : X → ℕ) (hcutoff : ∀ x,T.birth x≤cutoff x)
    (hseparate : ∀ x y,cutoff x<T.birth y → T.edge (T.birth y) x y →
      ¬T.edge (T.birth y) x (T.parent y))
    (hconnected : ∀ t,∀ x∈T.current t,∀ y∈T.current t,Relation.ReflTransGen (T.edge t) x y)
    (hoverlap : ∀ t,(T.current t∩T.current (t+1)).Nonempty) : False := by
  apply T.history.not_infinite_connected_replacing_stages T.prefix_finite bound hbound hpositive
    (T.infinite_of_unbounded_new hnew) cutoff (fun x t y => T.edge t x y)
    (current := T.current) (edge := T.edge)
  · intro x t y hedge
    exact T.birth_le_of_mem (T.edge_mem _ _ _ hedge).2
  · intro x u hu z hz hedge
    exact T.temporal_old_friend (hcutoff x) hu hz hedge
  · intro x y hy hedge
    exact T.born_friend_parent (hcutoff x) hy hedge
  · exact hseparate
  · intro x y hedge
    exact T.friend_before_or_after (cutoff x) hedge
  · exact hconnected
  · exact hoverlap
  · exact T.edge_symm
  · exact T.appears
  · intro t x y hedge
    exact ⟨t,hedge⟩

end ImpDichotomy.CSP.Population.StagedPopulation
