import ImpDichotomy.CSP.NamedScoreStages

/-!
# Actual physical-name stages and after-birth characteristic scores

Only persistent names that occur at score greater than one are included.
Old-name parent transport and score comparison prove that an occurring
physical name never returns after disappearing. Its temporal score is
nonincreasing after its actual first birth, including when it later
disappears and has score zero. Its fixed population strength is the actual
score at first birth, so changing a characteristic does not create a new
physical organism.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

def PhysicalName : Type := {n : ℕ | ∃ t,∃ v : Variable t,1<T.score t v ∧ (T.names t).name v=n}

def physicalObject (t : ℕ) (v : Variable t) (hv : 1<T.score t v) : T.PhysicalName :=
  ⟨(T.names t).name v,⟨t,v,hv,rfl⟩⟩

def physicalCurrent (t : ℕ) : Set T.PhysicalName :=
  {x | ∃ v : Variable t,1<T.score t v ∧ (T.names t).name v=x.val}

theorem physicalCurrent_finite (t : ℕ) : (T.physicalCurrent t).Finite := by
  letI : Finite (Variable t) := T.finite t
  let f : {v : Variable t // 1<T.score t v} → T.PhysicalName := fun v => T.physicalObject t v.val v.property
  apply (Set.finite_range f).subset
  rintro x ⟨v,hactive,hname⟩
  exact ⟨⟨v,hactive⟩,Subtype.ext hname⟩

theorem physicalAppears (x : T.PhysicalName) : ∃ t,x∈T.physicalCurrent t := by
  obtain ⟨t,v,hactive,hname⟩ := x.property
  exact ⟨t,v,hactive,hname⟩

theorem physical_no_return (s t : ℕ) (x : T.PhysicalName) (hst : s≤t)
    (hs : x∈T.physicalCurrent s) (hn : x∈T.physicalCurrent (t+1)) : x∈T.physicalCurrent t := by
  obtain ⟨a,ha,haname⟩ := hs
  obtain ⟨b,hb,hbname⟩ := hn
  have hold : (T.names (t+1)).name b<(T.names t).bound := by
    rw [hbname,←haname]
    exact ((T.names s).lt_bound a).trans_le (T.bound_mono hst)
  exact ⟨T.parent t b,lt_of_lt_of_le hb (T.score_parent_le t b),(T.old_parent_name t b hold).trans hbname⟩

noncomputable def physicalBirth (x : T.PhysicalName) : ℕ := by
  classical
  exact Nat.find (T.physicalAppears x)

theorem physical_mem_birth (x : T.PhysicalName) : x∈T.physicalCurrent (T.physicalBirth x) := by
  classical
  exact Nat.find_spec (T.physicalAppears x)

theorem physical_birth_le_of_mem {t : ℕ} {x : T.PhysicalName} (hx : x∈T.physicalCurrent t) :
    T.physicalBirth x≤t := by
  classical
  exact Nat.find_min' (T.physicalAppears x) hx

theorem physical_mem_between {s u t : ℕ} {x : T.PhysicalName}
    (hs : x∈T.physicalCurrent s) (hsu : s≤u) (hut : u≤t) :
    x∈T.physicalCurrent t → x∈T.physicalCurrent u := by
  induction hut with
  | refl => exact id
  | @step t hut ih =>
    intro hn
    exact ih (T.physical_no_return s t x (hsu.trans hut) hs hn)

noncomputable def physicalScore (t : ℕ) (x : T.PhysicalName) : ℕ := by
  classical
  exact if hx : x∈T.physicalCurrent t then T.score t (Classical.choose hx) else 0

theorem physicalScore_of_mem (t : ℕ) (x : T.PhysicalName) (v : Variable t)
    (hv : 1<T.score t v) (hname : (T.names t).name v=x.val) : T.physicalScore t x=T.score t v := by
  classical
  have hx : x∈T.physicalCurrent t := ⟨v,hv,hname⟩
  rw [physicalScore,dif_pos hx]
  have hchosen : Classical.choose hx=v := (T.names t).injective ((Classical.choose_spec hx).2.trans hname.symm)
  exact congrArg (T.score t) hchosen

theorem physicalScore_mono_after_birth (x : T.PhysicalName) (s t : ℕ)
    (hborn : T.physicalBirth x≤s) (hst : s≤t) : T.physicalScore t x≤T.physicalScore s x := by
  classical
  by_cases ht : x∈T.physicalCurrent t
  · have hs := T.physical_mem_between (T.physical_mem_birth x) hborn hst ht
    obtain ⟨a,ha,haname⟩ := hs
    obtain ⟨b,hb,hbname⟩ := ht
    rw [T.physicalScore_of_mem s x a ha haname,T.physicalScore_of_mem t x b hb hbname]
    exact T.score_le_of_name_eq hst a b (haname.trans hbname.symm)
  · rw [physicalScore,dif_neg ht]
    exact Nat.zero_le _

noncomputable def initialStrength (x : T.PhysicalName) : ℕ := T.physicalScore (T.physicalBirth x) x

theorem initialStrength_gt_one (x : T.PhysicalName) : 1<T.initialStrength x := by
  obtain ⟨v,hv,hname⟩ := T.physical_mem_birth x
  unfold initialStrength
  rw [T.physicalScore_of_mem _ x v hv hname]
  exact hv

theorem initialStrength_bound (bound : ℕ) (hbound : ∀ t v,T.score t v≤bound) (x : T.PhysicalName) :
    T.initialStrength x≤bound := by
  obtain ⟨v,hv,hname⟩ := T.physical_mem_birth x
  unfold initialStrength
  rw [T.physicalScore_of_mem _ x v hv hname]
  exact hbound _ _

end ImpDichotomy.CSP.Population.NamedScoreStages
