import ImpDichotomy.CSP.PhysicalNameScheduling
import ImpDichotomy.CSP.StagedPopulationTermination

/-!
# The population contradiction for the actual physical-name cover trace

The fixed strengths are the checked first-birth scores. The actual
T2-weight/T3-score scheduler proves infinitude and eventual stability.
The local fresh-child separation after stabilization gives the only
remaining temporal friendship condition; the parent and old-friend laws
are derived from the actual stage maps. The proved source-8.29 theorem
then contradicts connected physical stages with an actual common name.
No supplied History, infinite-population assertion, stabilization
principle or global solver theorem is used.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

theorem false_of_infinite_cover_schedule
    (chosen : ℕ → Option T.PhysicalName) (weight : ℕ → ℕ)
    (hstrict : ∀ t x,chosen t=some x → T.physicalScore (t+1) x<T.physicalScore t x)
    (hweight : ∀ t,chosen t=none → weight (t+1)<weight t)
    (nonstable : ℕ → T.PhysicalName → Prop)
    (hfair : ∀ t x y,nonstable t x → chosen t=some y → T.physicalBirth y≤T.physicalBirth x)
    (hpersist : ∀ x s t,T.physicalBirth x≤s → s≤t → nonstable t x → nonstable s x)
    (bound : ℕ) (hscore : ∀ t v,T.score t v≤bound)
    (hlocal : ∀ t x y,x∈T.physicalCurrent t → ¬nonstable t x → T.physicalBirth y=t+1 →
      T.physicalEdge (t+1) x y → ¬T.physicalEdge (t+1) x (T.physicalParentAt t y))
    (hconnected : ∀ t,∀ x∈T.physicalCurrent t,∀ y∈T.physicalCurrent t,
      Relation.ReflTransGen (T.physicalEdge t) x y)
    (hoverlap : ∀ t,(T.physicalCurrent t∩T.physicalCurrent (t+1)).Nonempty) : False := by
  classical
  choose cutoff hborn hstable using
    (fun x => T.physical_eventually_stable chosen weight hstrict hweight nonstable hfair hpersist x)
  have hseparate : ∀ x y,cutoff x<T.physicalBirth y → T.physicalEdge (T.physicalBirth y) x y →
      ¬T.physicalEdge (T.physicalBirth y) x (T.physicalPopulation.parent y) := by
    intro x y hy hedge
    let t := T.physicalBirth y-1
    have hypos : 0<T.physicalBirth y := by omega
    have hsucc : t+1=T.physicalBirth y := Nat.sub_add_cancel (by omega)
    have hcut : cutoff x≤t := by dsimp only [t]; omega
    have hxprev : x∈T.physicalCurrent t := by
      apply T.physical_mem_between (T.physical_mem_birth x) ((hborn x).trans hcut)
        (show t≤T.physicalBirth y from Nat.sub_le _ _)
      exact (T.physicalEdge_mem _ _ _ hedge).1
    have hedgeNext : T.physicalEdge (t+1) x y := hsucc.symm ▸ hedge
    have hnot := hlocal t x y hxprev (hstable x t hcut) hsucc.symm hedgeNext
    intro hbad
    apply hnot
    have hparent : T.physicalPopulation.parent y=T.physicalParentAt t y :=
      T.physicalPopulation.parent_of_pos hypos
    rw [hparent] at hbad
    exact hsucc.symm ▸ hbad
  apply T.physicalHistory.not_infinite_connected_replacing_stages T.physical_history_prefix_finite
    bound (T.initialStrength_bound bound hscore) (fun x => (T.initialStrength_gt_one x).pos)
    (T.physical_infinite_of_scheduler chosen weight hstrict hweight) cutoff
    (fun x t y => T.physicalEdge t x y)
    (current := T.physicalCurrent) (edge := T.physicalEdge)
  · intro x t y hedge
    exact T.physical_birth_le_of_mem (T.physicalEdge_mem _ _ _ hedge).2
  · intro x u hu z hz hedge
    exact T.physicalPopulation.temporal_old_friend (hborn x) hu hz hedge
  · intro x y hy hedge
    exact T.physicalPopulation.born_friend_parent (hborn x) hy hedge
  · exact hseparate
  · intro x y hedge
    exact T.physicalPopulation.friend_before_or_after (cutoff x) hedge
  · exact hconnected
  · exact hoverlap
  · exact T.physicalEdge_symm
  · exact T.physicalAppears
  · intro t x y hedge
    exact ⟨t,hedge⟩

end ImpDichotomy.CSP.Population.NamedScoreStages
