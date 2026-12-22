import ImpDichotomy.CSP.NamedScoreStages

/-!
# Population history constructed from literal persistent-name score stages

Every parent organism is the actual preceding-stage parent variable at
its actual score. Scores above one ensure that parent is an occurring
organism. Injective persistent names prove surviving organisms have
themselves as parent, while every genuine new organism has a strict
strength drop. The proved no-return theorem and the actual cover edge
pullback complete the finite-stage history constructor.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

def parentObject (t : ℕ) (v : Variable (t+1)) (hv : 1<T.score (t+1) v) : T.Organism :=
  T.object t (T.parent t v) (lt_of_lt_of_le hv (T.score_parent_le t v))

noncomputable def parentAt (t : ℕ) (x : T.Organism) : T.Organism := by
  classical
  exact if hx : x∈T.current (t+1) then
    T.parentObject t (Classical.choose hx) (by
      have hscore : T.score (t+1) (Classical.choose hx)=x.val.2 := congrArg Prod.snd (Classical.choose_spec hx)
      exact hscore.symm ▸ T.organism_score_gt_one x)
    else x

theorem parentAt_val (t : ℕ) (x : T.Organism) (v : Variable (t+1))
    (hv : T.valueAt (t+1) v=x.val) : (T.parentAt t x).val=T.valueAt t (T.parent t v) := by
  classical
  have hx : x∈T.current (t+1) := ⟨v,hv⟩
  rw [parentAt,dif_pos hx]
  have hchosen : Classical.choose hx=v := T.valueAt_injective (t+1) ((Classical.choose_spec hx).trans hv.symm)
  change T.valueAt t (T.parent t (Classical.choose hx))=T.valueAt t (T.parent t v)
  exact congrArg (fun u => T.valueAt t (T.parent t u)) hchosen

theorem parentAt_mem (t : ℕ) (x : T.Organism) (hx : x∈T.current (t+1)) :
    T.parentAt t x∈T.current t := by
  obtain ⟨v,hv⟩ := hx
  exact ⟨T.parent t v,(T.parentAt_val t x v hv).symm⟩

theorem parentAt_old (t : ℕ) (x : T.Organism) (hx : x∈T.current t)
    (hn : x∈T.current (t+1)) : T.parentAt t x=x := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hn
  have hname : (T.names t).name a=(T.names (t+1)).name b :=
    (congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm
  have hold : (T.names (t+1)).name b<(T.names t).bound := by
    rw [←hname]
    exact (T.names t).lt_bound a
  have hparent : T.parent t b=a := (T.names t).injective ((T.old_parent_name t b hold).trans hname.symm)
  apply Subtype.ext
  rw [T.parentAt_val t x b hb]
  exact hparent ▸ ha

theorem organism_new_strength (t : ℕ) (x : T.Organism) (hx : x∈T.current (t+1))
    (hnot : x∉T.current t) : x.val.2<(T.parentAt t x).val.2 := by
  obtain ⟨b,hb⟩ := hx
  rw [T.parentAt_val t x b hb]
  change x.val.2<T.score t (T.parent t b)
  have hscore : T.score (t+1) b=x.val.2 := congrArg Prod.snd hb
  rw [←hscore]
  by_cases hfresh : (T.names t).bound≤(T.names (t+1)).name b
  · exact T.fresh_score_lt t b hfresh
  · have hold : (T.names (t+1)).name b<(T.names t).bound := by omega
    have hle := T.score_parent_le t b
    have hne : T.score (t+1) b≠T.score t (T.parent t b) := by
      intro heq
      apply hnot
      refine ⟨T.parent t b,Prod.ext ?_ ?_⟩
      · exact (T.old_parent_name t b hold).trans (congrArg Prod.fst hb)
      · exact heq.symm.trans hscore
    omega

def organismEdge (t : ℕ) (x y : T.Organism) : Prop :=
  ∃ a b : Variable t,T.valueAt t a=x.val ∧ T.valueAt t b=y.val ∧ T.edge t a b

theorem organismEdge_mem (t : ℕ) (x y : T.Organism) (h : T.organismEdge t x y) :
    x∈T.current t ∧ y∈T.current t := by
  obtain ⟨a,b,ha,hb,_⟩ := h
  exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

theorem organismEdge_refl (t : ℕ) (x : T.Organism) (hx : x∈T.current t) :
    T.organismEdge t x x := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a,a,ha,ha,T.edge_refl t a⟩

theorem organismEdge_symm (t : ℕ) : Symmetric (T.organismEdge t) := by
  rintro x y ⟨a,b,ha,hb,hab⟩
  exact ⟨b,a,hb,ha,T.edge_symm t hab⟩

theorem organismEdge_parents (t : ℕ) (x y : T.Organism) (h : T.organismEdge (t+1) x y) :
    T.organismEdge t (T.parentAt t x) (T.parentAt t y) := by
  obtain ⟨a,b,ha,hb,hab⟩ := h
  exact ⟨T.parent t a,T.parent t b,(T.parentAt_val t x a ha).symm,
    (T.parentAt_val t y b hb).symm,T.edge_parents t a b hab⟩

noncomputable def stagedPopulation : StagedPopulation T.Organism where
  current := T.current
  current_finite := T.current_finite
  appears := T.appears
  parentAt := T.parentAt
  parent_mem := T.parentAt_mem
  parent_old := T.parentAt_old
  strength := fun x => x.val.2
  new_strength := T.organism_new_strength
  no_return := T.no_return
  edge := T.organismEdge
  edge_mem := T.organismEdge_mem
  edge_refl := T.organismEdge_refl
  edge_symm := T.organismEdge_symm
  edge_parents := T.organismEdge_parents

noncomputable def history : History T.Organism := T.stagedPopulation.history

theorem history_prefix_finite (cutoff : ℕ) : Set.Finite {x | T.history.birth x≤cutoff} :=
  T.stagedPopulation.prefix_finite cutoff

end ImpDichotomy.CSP.Population.NamedScoreStages
