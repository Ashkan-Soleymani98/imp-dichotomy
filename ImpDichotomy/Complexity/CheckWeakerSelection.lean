import ImpDichotomy.Complexity.MachineCheckWeakerInstance
import ImpDichotomy.Complexity.WeakerSupportGuards

/-! # Exact first changed coordinate selected by the weaker-instance check -/

namespace ImpDichotomy.Complexity.CheckWeakerInstanceMachine

open Algorithm WeakerCoordinateSupportMachine LocalWeakeningMachine

variable {D : Type} [Fintype D] [DecidableEq D] {n R r : ℕ}

private theorem first_false_iff (xs : List (Selected (D := D))) :
    (FindFirstMachine.select Prod.fst (false,(0,∅)) xs).2.1=false ↔
      ∀a∈xs,a.1=false := by
  induction xs with
  | nil => simp [FindFirstMachine.select]
  | cons a xs ih =>
    cases h : a.1 <;> simp [FindFirstMachine.select,h,ih]

private theorem first_true_mem (xs : List (Selected (D := D)))
    (h : (FindFirstMachine.select Prod.fst (false,(0,∅)) xs).2.1=true) :
    (FindFirstMachine.select Prod.fst (false,(0,∅)) xs).2∈xs := by
  induction xs with
  | nil => simp [FindFirstMachine.select] at h
  | cons a xs ih =>
    cases ha : a.1
    · simp only [FindFirstMachine.select,ha,Bool.false_eq_true,if_false] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)
    · simp only [FindFirstMachine.select,ha,if_true]
      exact List.mem_cons_self

theorem select_true_spec (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) (h : (select solve raw).1=true) :
    ∃x∈raw.1,select solve raw=entry solve (x,raw) ∧ (entry solve (x,raw)).1=true := by
  have hm := first_true_mem (entries solve raw) h
  obtain ⟨x,hx,heq⟩ := List.mem_map.mp hm
  exact ⟨x,hx,heq.symm,heq ▸ h⟩

theorem select_false_iff (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    (select solve raw).1=false ↔
      ∀x∈raw.1,values solve (x,raw)=DomainTableMachine.lookup (x,raw.2.1) := by
  rw [select,first_false_iff]
  simp only [entries,List.forall_mem_map,entry,decide_eq_false_iff_not,not_not]

theorem decision_true_spec (w : (Fin r→D)→D)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (h : (decision (R := R) w solve raw).1=true) :
    ∃x : P.vars,
      decision (R := R) w solve raw=
        (true,(x.val.val,values solve (x.val.val,simultaneousStrict (R := R) w raw))) ∧
      values solve (x.val.val,simultaneousStrict (R := R) w raw)≠P.domains x.val := by
  obtain ⟨x,hx,heq,hflag⟩ := select_true_spec solve (simultaneousStrict (R := R) w raw) h
  change x∈raw.1 at hx
  rw [hraw.1] at hx
  obtain ⟨y,_,hy⟩ := List.mem_map.mp hx
  subst x
  have hne : values solve (y.val.val,simultaneousStrict (R := R) w raw)≠P.domains y.val := by
    change decide (_≠_)=true at hflag
    simpa only [simultaneousStrict,hraw.2.1,DomainTableMachine.lookup_ofFn] using of_decide_eq_true hflag
  refine ⟨y,?_,hne⟩
  exact heq.trans (Prod.ext hflag rfl)

theorem decision_false_iff_supports (w : (Fin r→D)→D)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) :
    (decision (R := R) w solve raw).1=false ↔
      ∀x : P.vars,values solve (x.val.val,simultaneousStrict (R := R) w raw)=P.domains x.val := by
  rw [decision,select_false_iff]
  constructor
  · intro h x
    have hx : x.val.val∈raw.1 := by
      rw [hraw.1]
      exact List.mem_map.mpr ⟨x,finiteScopeEnumeration_complete _ x,rfl⟩
    simpa only [simultaneousStrict,hraw.2.1,DomainTableMachine.lookup_ofFn] using h x.val.val hx
  · intro h x hx
    change x∈raw.1 at hx
    rw [hraw.1] at hx
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hx
    subst x
    simpa only [simultaneousStrict,hraw.2.1,DomainTableMachine.lookup_ofFn] using h y

end ImpDichotomy.Complexity.CheckWeakerInstanceMachine
