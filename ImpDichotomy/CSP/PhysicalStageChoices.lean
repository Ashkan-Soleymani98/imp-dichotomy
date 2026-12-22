import ImpDichotomy.CSP.PhysicalStableNames
import ImpDichotomy.CSP.PhysicalNameAgeOrder

/-!
# Actual finite-stage choices discharge the physical scheduler laws

A chosen stage variable is mapped to its persistent name. Strict score
decrease is required only for same-name survivors; disappearance has
score zero automatically. Least numeric-name selection gives the actual
oldest-birth fairness by the proved age-order lemma. None remains exactly
the T2 branch, where the checked population weight strictly decreases.
-/

namespace ImpDichotomy.CSP.Population.NamedScoreStages

variable {Variable : ℕ → Type} (T : NamedScoreStages Variable)

def physicalChosen (chosen : ∀ t,Option {v : Variable t // 1<T.score t v})
    (t : ℕ) : Option T.PhysicalName :=
  (chosen t).map (fun v => T.physicalObject t v.val v.property)

theorem physicalChosen_eq_none_iff (chosen : ∀ t,Option {v : Variable t // 1<T.score t v}) (t : ℕ) :
    T.physicalChosen chosen t=none ↔ chosen t=none := by
  simp only [physicalChosen,Option.map_eq_none_iff]

theorem physicalChosen_strict
    (chosen : ∀ t,Option {v : Variable t // 1<T.score t v})
    (hstrict : ∀ t v,chosen t=some v → ∀ y : Variable (t+1),
      (T.names (t+1)).name y=(T.names t).name v.val → T.score (t+1) y<T.score t v.val) :
    ∀ t x,T.physicalChosen chosen t=some x → T.physicalScore (t+1) x<T.physicalScore t x := by
  classical
  intro t x hx
  cases heq : chosen t with
  | none => simp [physicalChosen,heq] at hx
  | some v =>
    have hxv : T.physicalObject t v.val v.property=x := by
      simpa only [physicalChosen,heq,Option.map_some,Option.some.injEq] using hx
    have hname : (T.names t).name v.val=x.val := congrArg Subtype.val hxv
    rw [T.physicalScore_of_mem t x v.val v.property hname]
    by_cases hn : x∈T.physicalCurrent (t+1)
    · obtain ⟨y,hy,hyname⟩ := hn
      rw [T.physicalScore_of_mem (t+1) x y hy hyname]
      exact hstrict t v heq y (hyname.trans hname.symm)
    · rw [physicalScore,dif_neg hn]
      exact (Nat.zero_lt_one.trans v.property)

theorem physicalChosen_fair
    (chosen : ∀ t,Option {v : Variable t // 1<T.score t v})
    (stable : ∀ t,Variable t → Prop)
    (hleast : ∀ t a b,¬stable t a → chosen t=some b → (T.names t).name b.val≤(T.names t).name a) :
    ∀ t x y,T.physicalNonstable stable t x → T.physicalChosen chosen t=some y →
      T.physicalBirth y≤T.physicalBirth x := by
  apply T.physical_fair_of_least_name
  intro t x y hx hy
  obtain ⟨a,_,haname,hanot⟩ := hx
  cases heq : chosen t with
  | none => simp [physicalChosen,heq] at hy
  | some b =>
    have hyb : T.physicalObject t b.val b.property=y := by
      simpa only [physicalChosen,heq,Option.map_some,Option.some.injEq] using hy
    have hbname : (T.names t).name b.val=y.val := congrArg Subtype.val hyb
    rw [←hbname,←haname]
    exact hleast t a b hanot heq

theorem false_of_local_finite_stage_schedule
    (stable : ∀ t,Variable t → Prop)
    (move : ∀ t,StableNameMove (T.names t) (T.names (t+1)) (T.parent t)
      (stable t) (stable (t+1)) (T.edge (t+1)))
    (chosen : ∀ t,Option {v : Variable t // 1<T.score t v}) (weight : ℕ → ℕ)
    (hstrict : ∀ t v,chosen t=some v → ∀ y : Variable (t+1),
      (T.names (t+1)).name y=(T.names t).name v.val → T.score (t+1) y<T.score t v.val)
    (hweight : ∀ t,chosen t=none → weight (t+1)<weight t)
    (hleast : ∀ t a b,¬stable t a → chosen t=some b → (T.names t).name b.val≤(T.names t).name a)
    (bound : ℕ) (hscore : ∀ t v,T.score t v≤bound)
    (hconnected : ∀ t,∀ x∈T.physicalCurrent t,∀ y∈T.physicalCurrent t,
      Relation.ReflTransGen (T.physicalEdge t) x y)
    (hoverlap : ∀ t,(T.physicalCurrent t∩T.physicalCurrent (t+1)).Nonempty) : False := by
  apply T.false_of_infinite_cover_schedule (T.physicalChosen chosen) weight
    (T.physicalChosen_strict chosen hstrict)
    (fun t ht => hweight t ((T.physicalChosen_eq_none_iff chosen t).mp ht))
    (T.physicalNonstable stable) (T.physicalChosen_fair chosen stable hleast)
    (T.physical_nonstable_persistence stable move) bound hscore
    (T.physical_fresh_separation stable move) hconnected hoverlap

end ImpDichotomy.CSP.Population.NamedScoreStages
