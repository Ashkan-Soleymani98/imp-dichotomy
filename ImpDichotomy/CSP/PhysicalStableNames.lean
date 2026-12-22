import ImpDichotomy.CSP.PhysicalNameTermination
import ImpDichotomy.CSP.LocalStableNameMoves

/-!
# Deriving temporal stability and separation from the actual local moves

A physical name is nonstable exactly when its actual occurring variable
is nonstable. The literal old-name stability laws of T2/T3 imply
after-birth persistence. Their fresh-name friendship exclusions imply
the temporal separation condition used in the population contradiction.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)
  (stable : ∀ t,Variable t → Prop)
  (move : ∀ t,StableNameMove (T.names t) (T.names (t+1)) (T.parent t)
    (stable t) (stable (t+1)) (T.edge (t+1)))

def physicalNonstable (t : ℕ) (x : T.PhysicalName) : Prop :=
  ∃ v : Variable t,1<T.score t v ∧ (T.names t).name v=x.val ∧ ¬stable t v

include move

theorem physical_nonstable_persistence (x : T.PhysicalName) (s t : ℕ)
    (hborn : T.physicalBirth x≤s) (hst : s≤t) :
    T.physicalNonstable stable t x → T.physicalNonstable stable s x := by
  induction hst with
  | refl => exact id
  | @step t hst ih =>
    rintro ⟨b,hb,hbname,hbnot⟩
    have hxnext : x∈T.physicalCurrent (t+1) := ⟨b,hb,hbname⟩
    have hxprev := T.physical_mem_between (T.physical_mem_birth x) (hborn.trans hst)
      (Nat.le_succ t) hxnext
    obtain ⟨a,_,haname⟩ := hxprev
    have hold : (T.names (t+1)).name b<(T.names t).bound := by
      rw [hbname,←haname]
      exact (T.names t).lt_bound a
    apply ih
    refine ⟨T.parent t b,lt_of_lt_of_le hb (T.score_parent_le t b),
      (T.old_parent_name t b hold).trans hbname,?_⟩
    intro hstable
    exact hbnot ((move t).old_stable b hold hstable)

theorem physical_fresh_separation (t : ℕ) (x y : T.PhysicalName)
    (hx : x∈T.physicalCurrent t) (hstable : ¬T.physicalNonstable stable t x)
    (hyborn : T.physicalBirth y=t+1) (hedge : T.physicalEdge (t+1) x y) :
    ¬T.physicalEdge (t+1) x (T.physicalParentAt t y) := by
  rintro ⟨a',c,ha',hc,haname',hcname,hparentEdge⟩
  obtain ⟨a,b,ha,hb,haname,hbname,hchildEdge⟩ := hedge
  have haa : a'=a := (T.names (t+1)).injective (haname'.trans haname.symm)
  subst a'
  obtain ⟨old,_,holdname⟩ := hx
  have haold : (T.names (t+1)).name a<(T.names t).bound := by
    rw [haname,←holdname]
    exact (T.names t).lt_bound old
  have hparentStable : stable t (T.parent t a) := by
    by_contra hnot
    exact hstable ⟨T.parent t a,lt_of_lt_of_le ha (T.score_parent_le t a),
      (T.old_parent_name t a haold).trans haname,hnot⟩
  have hbfresh : (T.names t).bound≤(T.names (t+1)).name b := by
    by_contra hnot
    have hbelow : (T.names (t+1)).name b<(T.names t).bound := by omega
    have hyPrev : y∈T.physicalCurrent t := ⟨T.parent t b,
      lt_of_lt_of_le hb (T.score_parent_le t b),(T.old_parent_name t b hbelow).trans hbname⟩
    have hle := T.physical_birth_le_of_mem hyPrev
    omega
  have hcParent : (T.names (t+1)).name c=(T.names t).name (T.parent t b) :=
    hcname.trans (T.physicalParentAt_val t y b hb hbname)
  exact (move t).fresh_separation a b c haold hparentStable hbfresh hcParent
    ⟨hchildEdge,hparentEdge⟩

end ImpDichotomy.CSP.Population.NamedScoreStages
