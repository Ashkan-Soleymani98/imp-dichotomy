import ImpDichotomy.CSP.CoverVariableNames
import ImpDichotomy.CSP.StagedPopulationHistory

/-!
# Actual organisms from persistent names and stage characteristic scores

An organism is an actual occurring pair of a persistent variable name
and a score greater than one. Bounded injective stage names make each
stage finite. Old names have nonincreasing scores; fresh names strictly
decrease from their actual parent's score. Name bounds and the actual
one-step parent map prove that an organism never returns after leaving.
The no-return premise of the finite-stage history is therefore derived
from the local cover naming and characteristic comparisons.
-/

namespace ImpDichotomy.CSP.Population

open Heterogeneous

structure NamedScoreStages (Variable : ℕ → Type) where
  finite : ∀ t,Finite (Variable t)
  names : ∀ t,FiniteVariableNames (Variable t)
  bound_step : ∀ t,(names t).bound≤(names (t+1)).bound
  score : ∀ t,Variable t → ℕ
  parent : ∀ t,Variable (t+1) → Variable t
  score_parent_le : ∀ t v,score (t+1) v≤score t (parent t v)
  old_parent_name : ∀ t v,(names (t+1)).name v<(names t).bound →
    (names t).name (parent t v)=(names (t+1)).name v
  fresh_score_lt : ∀ t v,(names t).bound≤(names (t+1)).name v →
    score (t+1) v<score t (parent t v)
  edge : ∀ t,Variable t → Variable t → Prop
  edge_refl : ∀ t v,edge t v v
  edge_symm : ∀ t,Symmetric (edge t)
  edge_parents : ∀ t u v,edge (t+1) u v → edge t (parent t u) (parent t v)

namespace NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

theorem bound_mono : Monotone (fun t => (T.names t).bound) :=
  monotone_nat_of_le_succ T.bound_step

def valueAt (t : ℕ) (v : Variable t) : ℕ×ℕ := ((T.names t).name v,T.score t v)

theorem valueAt_injective (t : ℕ) : Function.Injective (T.valueAt t) :=
  fun _ _ h => (T.names t).injective (congrArg Prod.fst h)

theorem score_le_of_name_eq {s t : ℕ} (hst : s≤t) (a : Variable s) :
    ∀ b : Variable t,(T.names s).name a=(T.names t).name b → T.score t b≤T.score s a := by
  induction hst with
  | refl =>
    intro b hab
    have heq := (T.names s).injective hab
    exact heq ▸ le_rfl
  | @step t hst ih =>
    intro b hab
    have hold : (T.names (t+1)).name b<(T.names t).bound := by
      rw [←hab]
      exact ((T.names s).lt_bound a).trans_le (T.bound_mono hst)
    have hparent := T.old_parent_name t b hold
    exact (T.score_parent_le t b).trans (ih (T.parent t b) (hab.trans hparent.symm))

theorem no_return_raw {s t : ℕ} (hst : s≤t) {p : ℕ×ℕ}
    (ha : ∃ a : Variable s,T.valueAt s a=p) (hb : ∃ b : Variable (t+1),T.valueAt (t+1) b=p) :
    ∃ c : Variable t,T.valueAt t c=p := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hname : (T.names s).name a=(T.names (t+1)).name b :=
    (congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm
  have hold : (T.names (t+1)).name b<(T.names t).bound := by
    rw [←hname]
    exact ((T.names s).lt_bound a).trans_le (T.bound_mono hst)
  have hparent := T.old_parent_name t b hold
  have hupper := T.score_le_of_name_eq hst a (T.parent t b) (hname.trans hparent.symm)
  have hlower := T.score_parent_le t b
  have hscoreA : T.score s a=p.2 := congrArg Prod.snd ha
  have hscoreB : T.score (t+1) b=p.2 := congrArg Prod.snd hb
  refine ⟨T.parent t b,Prod.ext ?_ ?_⟩
  · exact hparent.trans (congrArg Prod.fst hb)
  · change T.score t (T.parent t b)=p.2
    omega

def Organism : Type := {p : ℕ×ℕ | ∃ t,∃ v : Variable t,1<T.score t v ∧ T.valueAt t v=p}

def object (t : ℕ) (v : Variable t) (hv : 1<T.score t v) : T.Organism :=
  ⟨T.valueAt t v,⟨t,v,hv,rfl⟩⟩

theorem organism_score_gt_one (x : T.Organism) : 1<x.val.2 := by
  obtain ⟨t,v,hv,heq⟩ := x.property
  exact (congrArg Prod.snd heq) ▸ hv

def current (t : ℕ) : Set T.Organism := {x | ∃ v : Variable t,T.valueAt t v=x.val}

theorem current_finite (t : ℕ) : (T.current t).Finite := by
  letI : Finite (Variable t) := T.finite t
  let f : {v : Variable t // 1<T.score t v} → T.Organism := fun v => T.object t v.val v.property
  apply (Set.finite_range f).subset
  rintro x ⟨v,hv⟩
  have hscore : T.score t v=x.val.2 := congrArg Prod.snd hv
  have hactive : 1<T.score t v := hscore.symm ▸ T.organism_score_gt_one x
  exact ⟨⟨v,hactive⟩,Subtype.ext hv⟩

theorem appears (x : T.Organism) : ∃ t,x∈T.current t := by
  obtain ⟨t,v,_,heq⟩ := x.property
  exact ⟨t,v,heq⟩

theorem no_return (s t : ℕ) (x : T.Organism) (hst : s≤t)
    (hs : x∈T.current s) (hn : x∈T.current (t+1)) : x∈T.current t :=
  T.no_return_raw hst hs hn

end NamedScoreStages
end ImpDichotomy.CSP.Population
