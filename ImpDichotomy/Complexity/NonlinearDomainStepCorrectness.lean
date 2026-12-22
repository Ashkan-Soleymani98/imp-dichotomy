import ImpDichotomy.Complexity.MachineNonlinearDomainStep

/-! # Literal first-choice and all-data mass descent for nonlinear steps -/

namespace ImpDichotomy.Complexity.NonlinearDomainStepMachine

open NonlinearDomainCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

theorem select_nil (w : (Fin r→D)→D) (kind : Kind) (domains : List (Finset D)) :
    select w kind ([],domains)=(false,(0,∅)) := rfl

theorem select_cons (w : (Fin r→D)→D) (kind : Kind) (x : ℕ)
    (xs : List ℕ) (domains : List (Finset D)) :
    select w kind (x::xs,domains)=
      if (choice w kind (DomainTableMachine.lookup (x,domains))).1 then
        entry w kind (x,domains) else select w kind (xs,domains) := by
  unfold select choices
  simp only [List.map_cons,FindFirstMachine.select]
  simp only [entry]
  split_ifs <;> rfl

theorem select_spec (w : (Fin r→D)→D) (kind : Kind) (xs : List ℕ)
    (domains : List (Finset D)) (h : (select w kind (xs,domains)).1=true) :
    (select w kind (xs,domains)).2.1∈xs ∧
    Candidate w kind (DomainTableMachine.lookup ((select w kind (xs,domains)).2.1,domains))
      (select w kind (xs,domains)).2.2 := by
  induction xs with
  | nil => simp only [select_nil,Bool.false_eq_true] at h
  | cons x xs ih =>
    rw [select_cons] at h ⊢
    by_cases hx : (choice w kind (DomainTableMachine.lookup (x,domains))).1=true
    · simp only [hx,if_true,entry] at h ⊢
      exact ⟨List.mem_cons_self,(choice_spec w kind _ hx).1⟩
    · have hf : (choice w kind (DomainTableMachine.lookup (x,domains))).1=false := Bool.eq_false_iff.mpr hx
      simp only [hf,Bool.false_eq_true,if_false] at h ⊢
      obtain ⟨hmem,hcandidate⟩ := ih h
      exact ⟨List.mem_cons_of_mem x hmem,hcandidate⟩

theorem select_false_iff (w : (Fin r→D)→D) (kind : Kind) (xs : List ℕ)
    (domains : List (Finset D)) :
    (select w kind (xs,domains)).1=false ↔
      ∀x∈xs,(choice w kind (DomainTableMachine.lookup (x,domains))).1=false := by
  induction xs with
  | nil => simp [select_nil]
  | cons x xs ih =>
    rw [select_cons]
    cases hx : (choice w kind (DomainTableMachine.lookup (x,domains))).1 <;>
      simp [hx,entry,ih]

theorem decision_spec (w : (Fin r→D)→D) (xs : List ℕ) (domains : List (Finset D))
    (h : (decision w (xs,domains)).1=true) :
    let chosen := decision w (xs,domains)
    chosen.2.2.1∈xs ∧ Candidate w chosen.2.1
      (DomainTableMachine.lookup (chosen.2.2.1,domains)) chosen.2.2.2 ∧
    (chosen.2.1≠0 → ∀x∈xs,(choice w 0 (DomainTableMachine.lookup (x,domains))).1=false) ∧
    (chosen.2.1=2 → ∀x∈xs,(choice w 1 (DomainTableMachine.lookup (x,domains))).1=false) := by
  dsimp only
  unfold decision at h ⊢
  by_cases h0 : (select w 0 (xs,domains)).1=true
  · simp only [h0,if_true,tag] at h ⊢
    exact ⟨(select_spec w 0 xs domains h0).1,(select_spec w 0 xs domains h0).2,
      fun hn => (hn rfl).elim,fun hn => (by decide : (0 : Kind)≠2) hn |>.elim⟩
  · have hf0 : (select w 0 (xs,domains)).1=false := Bool.eq_false_iff.mpr h0
    simp only [hf0,Bool.false_eq_true,if_false] at h ⊢
    by_cases h1 : (select w 1 (xs,domains)).1=true
    · simp only [h1,if_true,tag] at h ⊢
      exact ⟨(select_spec w 1 xs domains h1).1,(select_spec w 1 xs domains h1).2,
        fun _ => (select_false_iff w 0 xs domains).mp hf0,
        fun hn => (by decide : (1 : Kind)≠2) hn |>.elim⟩
    · have hf1 : (select w 1 (xs,domains)).1=false := Bool.eq_false_iff.mpr h1
      simp only [hf1,Bool.false_eq_true,if_false,tag] at h ⊢
      exact ⟨(select_spec w 2 xs domains h).1,(select_spec w 2 xs domains h).2,
        fun _ => (select_false_iff w 0 xs domains).mp hf0,
        fun _ => (select_false_iff w 1 xs domains).mp hf1⟩

theorem decision_false_iff (w : (Fin r→D)→D) (xs : List ℕ) (domains : List (Finset D)) :
    (decision w (xs,domains)).1=false ↔
      (∀x∈xs,(choice w 0 (DomainTableMachine.lookup (x,domains))).1=false) ∧
      (∀x∈xs,(choice w 1 (DomainTableMachine.lookup (x,domains))).1=false) ∧
      (∀x∈xs,(choice w 2 (DomainTableMachine.lookup (x,domains))).1=false) := by
  unfold decision
  cases h0 : (select w 0 (xs,domains)).1 <;>
    cases h1 : (select w 1 (xs,domains)).1 <;>
    cases h2 : (select w 2 (xs,domains)).1 <;>
    simp [h0,h1,h2,tag,←select_false_iff]

theorem decision_name_bound (w : (Fin r→D)→D) (xs : List ℕ) (domains : List (Finset D))
    (h : (decision w (xs,domains)).1=true) :
    (decision w (xs,domains)).2.2.1<domains.length := by
  have hc := (decision_spec w xs domains h).2.1
  by_contra hn
  have hnone : domains[(decision w (xs,domains)).2.2.1]?=none := List.getElem?_eq_none (by omega)
  have hl : DomainTableMachine.lookup ((decision w (xs,domains)).2.2.1,domains)=∅ := by
    simp only [DomainTableMachine.lookup,hnone,Option.getD_none]
  obtain ⟨a,ha⟩ := hc.1
  have hm := hc.2.1.subset ha
  rw [hl] at hm
  exact Finset.notMem_empty a hm

theorem domain_update_mass_lt (domains : List (Finset D)) (x : ℕ) (B : Finset D)
    (hx : x<domains.length) (hB : B⊂DomainTableMachine.lookup (x,domains)) :
    DomainTableMachine.mass (ScopedDomainUpdateMachine.domains (domains,(x,B)))<
      DomainTableMachine.mass domains := by
  let P : CSP.ScopedInstance (Fin domains.length) D := {
    vars := Finset.univ
    domains := domains.get
    constraints := []
    scopes_subset := by simp }
  have hlist : List.ofFn P.domains=domains := List.ofFn_get domains
  let i : Fin domains.length := ⟨x,hx⟩
  have hlookup : DomainTableMachine.lookup (x,domains)=P.domains i := by
    have hh := DomainTableMachine.lookup_ofFn P.domains i
    rwa [hlist] at hh
  rw [hlookup] at hB
  rw [←hlist,ScopedDomainUpdateMachine.domains_canonical P i B,
    DomainTableMachine.mass_ofFn,DomainTableMachine.mass_ofFn]
  exact ScopedDomainUpdateMachine.updatedDomains_mass_lt P i B hB

theorem run_mass_lt (w : (Fin r→D)→D) (raw : ScopedInstanceMachine.Data (D := D))
    (h : (run w raw).1.1=true) :
    DomainTableMachine.mass (run w raw).2.2.1<DomainTableMachine.mass raw.2.1 := by
  have hc := decision_spec w raw.1 raw.2.1 h
  have hb := decision_name_bound w raw.1 raw.2.1 h
  dsimp only [run,applyDecision,context] at h ⊢
  rw [if_pos h]
  exact domain_update_mass_lt raw.2.1 _ _ hb hc.2.1.2.1

theorem run_failed (w : (Fin r→D)→D) (raw : ScopedInstanceMachine.Data (D := D))
    (h : (run w raw).1.1=false) : (run w raw).2=raw := by
  dsimp only [run,applyDecision] at h ⊢
  rw [if_neg (by simp only [h,Bool.false_eq_true,not_false_eq_true])]

end ImpDichotomy.Complexity.NonlinearDomainStepMachine
