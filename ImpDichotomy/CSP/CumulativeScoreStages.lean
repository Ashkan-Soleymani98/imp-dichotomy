import ImpDichotomy.CSP.NamedScorePopulation

/-!
# Cumulative born organisms and literal physical-name parent transport

Source friendship concerns physical variables, independently of which
characteristic version was current at a particular time. The cumulative
stage therefore retains every organism already born. A new organism's
parent is its actual first-birth parent; old organisms remain themselves.
Persistent name bounds prove exact transport of physical names even for
older, no-longer-current characteristic versions.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

def cumulative (t : ℕ) : Set T.Organism := {x | T.stagedPopulation.birth x≤t}

theorem cumulative_finite (t : ℕ) : (T.cumulative t).Finite := T.stagedPopulation.prefix_finite t

theorem cumulative_appears (x : T.Organism) : ∃ t,x∈T.cumulative t :=
  ⟨T.stagedPopulation.birth x,by change T.stagedPopulation.birth x≤T.stagedPopulation.birth x; exact le_rfl⟩

theorem raw_mem_of_birth_eq {t : ℕ} {x : T.Organism} (hx : T.stagedPopulation.birth x=t) :
    x∈T.current t := hx ▸ T.stagedPopulation.mem_birth x

noncomputable def cumulativeParent (t : ℕ) (x : T.Organism) : T.Organism :=
  if T.stagedPopulation.birth x=t+1 then T.stagedPopulation.parent x else x

theorem cumulativeParent_mem (t : ℕ) (x : T.Organism) (hx : x∈T.cumulative (t+1)) :
    T.cumulativeParent t x∈T.cumulative t := by
  change T.stagedPopulation.birth x≤t+1 at hx
  by_cases hb : T.stagedPopulation.birth x=t+1
  · rw [cumulativeParent,if_pos hb]
    have h := T.stagedPopulation.parent_birth (x := x) (by omega)
    change T.stagedPopulation.birth (T.stagedPopulation.parent x)≤t
    omega
  · rw [cumulativeParent,if_neg hb]
    change T.stagedPopulation.birth x≤t
    omega

theorem cumulativeParent_old (t : ℕ) (x : T.Organism) (hx : x∈T.cumulative t) :
    T.cumulativeParent t x=x := by
  change T.stagedPopulation.birth x≤t at hx
  rw [cumulativeParent,if_neg (by omega)]

theorem cumulative_new_strength (t : ℕ) (x : T.Organism) (hx : x∈T.cumulative (t+1))
    (hnot : x∉T.cumulative t) : x.val.2<(T.cumulativeParent t x).val.2 := by
  change T.stagedPopulation.birth x≤t+1 at hx
  change ¬T.stagedPopulation.birth x≤t at hnot
  have hb : T.stagedPopulation.birth x=t+1 := by omega
  rw [cumulativeParent,if_pos hb]
  exact T.stagedPopulation.parent_strength (by omega)

theorem parentAt_name_of_old (t : ℕ) (x : T.Organism) (hx : x.val.1<(T.names t).bound) :
    (T.parentAt t x).val.1=x.val.1 := by
  classical
  by_cases hn : x∈T.current (t+1)
  · obtain ⟨v,hv⟩ := hn
    rw [T.parentAt_val t x v hv]
    have hname : (T.names (t+1)).name v=x.val.1 := congrArg Prod.fst hv
    have hbelow : (T.names (t+1)).name v<(T.names t).bound := by rw [hname]; exact hx
    exact (T.old_parent_name t v hbelow).trans hname
  · rw [parentAt,dif_neg hn]

theorem cumulativeParent_name_of_old (t : ℕ) (x : T.Organism) (hx : x.val.1<(T.names t).bound) :
    (T.cumulativeParent t x).val.1=x.val.1 := by
  by_cases hb : T.stagedPopulation.birth x=t+1
  · rw [cumulativeParent,if_pos hb,T.stagedPopulation.parent_of_pos (by omega),hb]
    simpa only [Nat.add_sub_cancel] using T.parentAt_name_of_old t x hx
  · rw [cumulativeParent,if_neg hb]

theorem cumulativeParent_name_at_next (t : ℕ) (x : T.Organism) (hx : x∈T.cumulative (t+1))
    (a : Variable (t+1)) (ha : (T.names (t+1)).name a=x.val.1) :
    (T.cumulativeParent t x).val.1=(T.names t).name (T.parent t a) := by
  change T.stagedPopulation.birth x≤t+1 at hx
  by_cases hb : T.stagedPopulation.birth x=t+1
  · obtain ⟨b,hbraw⟩ := T.raw_mem_of_birth_eq hb
    have hab : b=a := (T.names (t+1)).injective ((congrArg Prod.fst hbraw).trans ha.symm)
    have haraw : T.valueAt (t+1) a=x.val := hab ▸ hbraw
    rw [cumulativeParent,if_pos hb,T.stagedPopulation.parent_of_pos (by omega),hb]
    change (T.parentAt (t+1-1) x).val.1=(T.names t).name (T.parent t a)
    rw [Nat.add_sub_cancel]
    exact congrArg Prod.fst (T.parentAt_val t x a haraw)
  · have hbt : T.stagedPopulation.birth x≤t := by omega
    obtain ⟨b,hbraw⟩ := T.stagedPopulation.mem_birth x
    have hxold : x.val.1<(T.names t).bound := by
      rw [←congrArg Prod.fst hbraw]
      exact ((T.names (T.stagedPopulation.birth x)).lt_bound b).trans_le (T.bound_mono hbt)
    have hbelow : (T.names (t+1)).name a<(T.names t).bound := by rw [ha]; exact hxold
    have hparent := T.old_parent_name t a hbelow
    exact (T.cumulativeParent_name_of_old t x hxold).trans (hparent.trans ha).symm

def physicalFriendBefore (t : ℕ) (a b : ℕ) : Prop :=
  ∃ s,s≤t ∧ ∃ u v : Variable s,
    1<T.score s u ∧ 1<T.score s v ∧ (T.names s).name u=a ∧ (T.names s).name v=b ∧ T.edge s u v

theorem physicalFriendBefore_symm {t a b : ℕ} (h : T.physicalFriendBefore t a b) :
    T.physicalFriendBefore t b a := by
  obtain ⟨s,hs,u,v,hu,hv,hua,hvb,hedge⟩ := h
  exact ⟨s,hs,v,u,hv,hu,hvb,hua,T.edge_symm s hedge⟩

def cumulativeEdge (t : ℕ) (x y : T.Organism) : Prop :=
  x∈T.cumulative t ∧ y∈T.cumulative t ∧ T.physicalFriendBefore t x.val.1 y.val.1

theorem cumulativeEdge_refl (t : ℕ) (x : T.Organism) (hx : x∈T.cumulative t) :
    T.cumulativeEdge t x x := by
  obtain ⟨v,hv⟩ := T.stagedPopulation.mem_birth x
  have hactive : 1<T.score (T.stagedPopulation.birth x) v := by
    have hscore : T.score (T.stagedPopulation.birth x) v=x.val.2 := congrArg Prod.snd hv
    exact hscore.symm ▸ T.organism_score_gt_one x
  exact ⟨hx,hx,T.stagedPopulation.birth x,hx,v,v,hactive,hactive,
    congrArg Prod.fst hv,congrArg Prod.fst hv,T.edge_refl _ _⟩

theorem cumulativeEdge_symm (t : ℕ) : Symmetric (T.cumulativeEdge t) := by
  rintro x y ⟨hx,hy,hphys⟩
  exact ⟨hy,hx,T.physicalFriendBefore_symm hphys⟩

end ImpDichotomy.CSP.Population.NamedScoreStages
