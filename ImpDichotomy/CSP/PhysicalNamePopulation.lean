import ImpDichotomy.CSP.PhysicalNameStages

/-!
# A population of physical names with fixed first-birth strengths

Actual names retain their identities when a characteristic changes.
A newly appearing physical name must be fresh, hence its first score is
strictly below its parent's current score. The parent's current score is
at most its first-birth score by the proved same-name monotonicity. This
constructs the source population with bounded fixed strengths directly
on physical names, so an actual common variable gives exact stage overlap.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

def physicalParentObject (t : ℕ) (v : Variable (t+1)) (hv : 1<T.score (t+1) v) : T.PhysicalName :=
  T.physicalObject t (T.parent t v) (lt_of_lt_of_le hv (T.score_parent_le t v))

noncomputable def physicalParentAt (t : ℕ) (x : T.PhysicalName) : T.PhysicalName := by
  classical
  exact if hx : x∈T.physicalCurrent (t+1) then
    T.physicalParentObject t (Classical.choose hx) (Classical.choose_spec hx).1
    else x

theorem physicalParentAt_val (t : ℕ) (x : T.PhysicalName) (v : Variable (t+1))
    (hv : 1<T.score (t+1) v) (hname : (T.names (t+1)).name v=x.val) :
    (T.physicalParentAt t x).val=(T.names t).name (T.parent t v) := by
  classical
  have hx : x∈T.physicalCurrent (t+1) := ⟨v,hv,hname⟩
  rw [physicalParentAt,dif_pos hx]
  have hchosen : Classical.choose hx=v :=
    (T.names (t+1)).injective ((Classical.choose_spec hx).2.trans hname.symm)
  change (T.names t).name (T.parent t (Classical.choose hx))=(T.names t).name (T.parent t v)
  exact congrArg (fun u => (T.names t).name (T.parent t u)) hchosen

theorem physicalParentAt_mem (t : ℕ) (x : T.PhysicalName) (hx : x∈T.physicalCurrent (t+1)) :
    T.physicalParentAt t x∈T.physicalCurrent t := by
  obtain ⟨v,hv,hname⟩ := hx
  exact ⟨T.parent t v,lt_of_lt_of_le hv (T.score_parent_le t v),
    (T.physicalParentAt_val t x v hv hname).symm⟩

theorem physicalParentAt_old (t : ℕ) (x : T.PhysicalName) (hx : x∈T.physicalCurrent t)
    (hn : x∈T.physicalCurrent (t+1)) : T.physicalParentAt t x=x := by
  obtain ⟨a,ha,haname⟩ := hx
  obtain ⟨b,hb,hbname⟩ := hn
  have hold : (T.names (t+1)).name b<(T.names t).bound := by
    rw [hbname,←haname]
    exact (T.names t).lt_bound a
  apply Subtype.ext
  rw [T.physicalParentAt_val t x b hb hbname]
  exact (T.old_parent_name t b hold).trans hbname

theorem physical_birth_eq_succ_of_new (t : ℕ) (x : T.PhysicalName)
    (hx : x∈T.physicalCurrent (t+1)) (hnot : x∉T.physicalCurrent t) : T.physicalBirth x=t+1 := by
  have hle := T.physical_birth_le_of_mem hx
  have hnotborn : ¬T.physicalBirth x≤t :=
    fun hb => hnot (T.physical_no_return _ _ x hb (T.physical_mem_birth x) hx)
  omega

theorem physical_new_initialStrength (t : ℕ) (x : T.PhysicalName)
    (hx : x∈T.physicalCurrent (t+1)) (hnot : x∉T.physicalCurrent t) :
    T.initialStrength x<T.initialStrength (T.physicalParentAt t x) := by
  have hbirth := T.physical_birth_eq_succ_of_new t x hx hnot
  obtain ⟨b,hb,hbname⟩ := hx
  have hfresh : (T.names t).bound≤(T.names (t+1)).name b := by
    by_contra hbelow
    have hold : (T.names (t+1)).name b<(T.names t).bound := by omega
    exact hnot ⟨T.parent t b,lt_of_lt_of_le hb (T.score_parent_le t b),
      (T.old_parent_name t b hold).trans hbname⟩
  have hchild : T.initialStrength x=T.score (t+1) b := by
    unfold initialStrength
    rw [hbirth,T.physicalScore_of_mem (t+1) x b hb hbname]
  have hpActive : 1<T.score t (T.parent t b) := lt_of_lt_of_le hb (T.score_parent_le t b)
  have hpName : (T.names t).name (T.parent t b)=(T.physicalParentAt t x).val :=
    (T.physicalParentAt_val t x b hb hbname).symm
  have hpMem : T.physicalParentAt t x∈T.physicalCurrent t := ⟨T.parent t b,hpActive,hpName⟩
  have hpScore := T.physicalScore_of_mem t (T.physicalParentAt t x) (T.parent t b) hpActive hpName
  have hpUpper := T.physicalScore_mono_after_birth (T.physicalParentAt t x)
    (T.physicalBirth (T.physicalParentAt t x)) t le_rfl (T.physical_birth_le_of_mem hpMem)
  change T.physicalScore t (T.physicalParentAt t x)≤T.initialStrength (T.physicalParentAt t x) at hpUpper
  rw [hpScore] at hpUpper
  rw [hchild]
  exact (T.fresh_score_lt t b hfresh).trans_le hpUpper

def physicalEdge (t : ℕ) (x y : T.PhysicalName) : Prop :=
  ∃ a b : Variable t,1<T.score t a ∧ 1<T.score t b ∧
    (T.names t).name a=x.val ∧ (T.names t).name b=y.val ∧ T.edge t a b

theorem physicalEdge_mem (t : ℕ) (x y : T.PhysicalName) (h : T.physicalEdge t x y) :
    x∈T.physicalCurrent t ∧ y∈T.physicalCurrent t := by
  obtain ⟨a,b,ha,hb,haname,hbname,_⟩ := h
  exact ⟨⟨a,ha,haname⟩,⟨b,hb,hbname⟩⟩

theorem physicalEdge_refl (t : ℕ) (x : T.PhysicalName) (hx : x∈T.physicalCurrent t) :
    T.physicalEdge t x x := by
  obtain ⟨a,ha,haname⟩ := hx
  exact ⟨a,a,ha,ha,haname,haname,T.edge_refl t a⟩

theorem physicalEdge_symm (t : ℕ) : Symmetric (T.physicalEdge t) := by
  rintro x y ⟨a,b,ha,hb,haname,hbname,hedge⟩
  exact ⟨b,a,hb,ha,hbname,haname,T.edge_symm t hedge⟩

theorem physicalEdge_parents (t : ℕ) (x y : T.PhysicalName) (h : T.physicalEdge (t+1) x y) :
    T.physicalEdge t (T.physicalParentAt t x) (T.physicalParentAt t y) := by
  obtain ⟨a,b,ha,hb,haname,hbname,hedge⟩ := h
  exact ⟨T.parent t a,T.parent t b,lt_of_lt_of_le ha (T.score_parent_le t a),
    lt_of_lt_of_le hb (T.score_parent_le t b),(T.physicalParentAt_val t x a ha haname).symm,
    (T.physicalParentAt_val t y b hb hbname).symm,T.edge_parents t a b hedge⟩

noncomputable def physicalPopulation : StagedPopulation T.PhysicalName where
  current := T.physicalCurrent
  current_finite := T.physicalCurrent_finite
  appears := T.physicalAppears
  parentAt := T.physicalParentAt
  parent_mem := T.physicalParentAt_mem
  parent_old := T.physicalParentAt_old
  strength := T.initialStrength
  new_strength := T.physical_new_initialStrength
  no_return := T.physical_no_return
  edge := T.physicalEdge
  edge_mem := T.physicalEdge_mem
  edge_refl := T.physicalEdge_refl
  edge_symm := T.physicalEdge_symm
  edge_parents := T.physicalEdge_parents

noncomputable def physicalHistory : History T.PhysicalName := T.physicalPopulation.history

theorem physical_history_birth (x : T.PhysicalName) : T.physicalHistory.birth x=T.physicalBirth x := rfl

theorem physical_history_prefix_finite (cutoff : ℕ) : Set.Finite {x | T.physicalHistory.birth x≤cutoff} :=
  T.physicalPopulation.prefix_finite cutoff

end ImpDichotomy.CSP.Population.NamedScoreStages
