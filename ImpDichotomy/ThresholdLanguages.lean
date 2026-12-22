import ImpDichotomy.Algorithm.NumberedSingletons
import ImpDichotomy.Threshold
import ImpDichotomy.Reduction.BooleanNAE

/-!
# The paper's languages with prescribed positive degree thresholds

The domain is exactly {0,...,k}. Unary relations are {0,i} for positive i.
Eight guarded relations impose the corresponding Boolean ternary clause
only when the first k coordinates are exactly 1,...,k. All-zero assignments
satisfy every instance, including instances with repeated scopes.
-/

namespace ImpDichotomy.PrescribedThreshold

open Algorithm.NumberedSingletons
open scoped Classical

abbrev Domain (k : ℕ) := Fin (k+1)
abbrev Symbol (k : ℕ) := Fin k ⊕ (Fin 3 → Fin 2)

def arity (k : ℕ) : Symbol k → ℕ
  | .inl _ => 1
  | .inr _ => k+3

def Guard (k : ℕ) (a : Fin (k+3) → Domain k) : Prop :=
  ∀ j : Fin k, a (j.castAdd 3) = j.succ

def Clause (k : ℕ) (b : Fin 3 → Fin 2) (a : Fin (k+3) → Domain k) : Prop :=
  ¬Guard k a ∨ ((∀ j : Fin 3, (a (Fin.natAdd k j)).val ≤ 1) ∧
    ∃ j : Fin 3, (a (Fin.natAdd k j)).val ≠ (b j).val)

noncomputable def table (k : ℕ) : (s : Symbol k) → Finset (Fin (arity k s) → Domain k)
  | .inl i => Finset.univ.filter (fun a : Fin 1 → Domain k => a 0=0 ∨ a 0=i.succ)
  | .inr b => Finset.univ.filter (Clause k b)

noncomputable def language (k : ℕ) : Language (Domain k) :=
  numberedLanguage (Fintype.equivFin (Symbol k)) (arity k) (table k)

@[simp] theorem mem_unary (k : ℕ) (i : Fin k) (a : Fin 1 → Domain k) :
    a ∈ table k (.inl i) ↔ a 0=0 ∨ a 0=i.succ := by simp [table]

@[simp] theorem mem_clause (k : ℕ) (b : Fin 3 → Fin 2) (a : Fin (k+3) → Domain k) :
    a ∈ table k (.inr b) ↔ Clause k b a := by simp [table]

theorem zero_guard_inactive (k : ℕ) (hk : 1≤k) : ¬Guard k (fun _ => 0) := by
  intro h
  have heq := congrArg Fin.val (h ⟨0,by omega⟩)
  simp at heq

theorem zero_in_table (k : ℕ) (hk : 1≤k) (s : Symbol k) :
    (fun _ => (0 : Domain k)) ∈ table k s := by
  cases s with
  | inl i => exact (mem_unary k i _).mpr (Or.inl rfl)
  | inr b => exact (mem_clause k b _).mpr (Or.inl (zero_guard_inactive k hk))

theorem all_zero_solution (k : ℕ) (hk : 1≤k) {X : Type} (P : Instance (language k) X) :
    (fun _ => (0 : Domain k)) ∈ P.Solutions := by
  intro c _
  change (fun _ => (0 : Domain k)) ∈ table k ((Fintype.equivFin (Symbol k)).symm c.symbol)
  exact zero_in_table k hk _

theorem every_instance_satisfiable (k : ℕ) (hk : 1≤k) {X : Type}
    (P : Instance (language k) X) : P.Solutions.Nonempty :=
  ⟨fun _ => 0,all_zero_solution k hk P⟩

theorem endomorphism_iff (k : ℕ) (e : Domain k → Domain k) :
    IsEndomorphism (language k) e ↔ ∀ (s : Symbol k) (a : Fin (arity k s) → Domain k),
      a ∈ table k s → (e ∘ a) ∈ table k s := by
  let P : Symbol k → Prop := fun s => ∀ a : Fin (arity k s) → Domain k,
    a ∈ table k s → (e ∘ a) ∈ table k s
  constructor
  · intro h s
    have hs : P ((Fintype.equivFin (Symbol k)).symm (Fintype.equivFin (Symbol k) s)) :=
      h (Fintype.equivFin (Symbol k) s)
    simpa using hs
  · intro h r
    exact h ((Fintype.equivFin (Symbol k)).symm r)

def keep (k : ℕ) (A : Finset (Fin k)) (a : Domain k) : Domain k :=
  Fin.cases 0 (fun i => if i∈A then i.succ else 0) a

@[simp] theorem keep_zero (k : ℕ) (A : Finset (Fin k)) : keep k A 0 = 0 := rfl

@[simp] theorem keep_succ (k : ℕ) (A : Finset (Fin k)) (i : Fin k) :
    keep k A i.succ = if i∈A then i.succ else 0 := rfl

@[simp] theorem keep_univ (k : ℕ) (a : Domain k) : keep k Finset.univ a = a := by
  cases a using Fin.cases with
  | zero => rfl
  | succ i => simp

theorem keep_omits (k : ℕ) (A : Finset (Fin k)) (j : Fin k) (hj : j∉A) (a : Domain k) :
    keep k A a ≠ j.succ := by
  have hzero : (0 : Domain k)≠j.succ := by
    intro h
    have heq := congrArg Fin.val h
    simp at heq
  cases a using Fin.cases with
  | zero => exact hzero
  | succ i =>
    by_cases hi : i∈A
    · simp only [keep_succ,if_pos hi]
      intro heq
      exact hj ((Fin.succ_inj.mp heq) ▸ hi)
    · simpa only [keep_succ,if_neg hi] using hzero

theorem keep_isEndomorphism (k : ℕ) (A : Finset (Fin k)) : IsEndomorphism (language k) (keep k A) := by
  apply (endomorphism_iff k _).mpr
  intro s a ha
  cases s with
  | inl i =>
    apply (mem_unary k i _).mpr
    rcases (mem_unary k i a).mp ha with hz | hi
    · exact Or.inl (by simp [Function.comp_def,hz])
    · by_cases hm : i∈A
      · exact Or.inr (by simp [Function.comp_def,hi,hm])
      · exact Or.inl (by simp [Function.comp_def,hi,hm])
  | inr b =>
    by_cases hA : A=Finset.univ
    · subst A
      simpa only [Function.comp_def,keep_univ] using ha
    · obtain ⟨j,hj⟩ : ∃ j : Fin k, j∉A := by
        simpa only [Finset.eq_univ_iff_forall,not_forall] using hA
      apply (mem_clause k b _).mpr
      left
      intro hguard
      exact keep_omits k A j hj (a (j.castAdd 3)) (hguard j)

def keepEndomorphism (k : ℕ) (A : Finset (Fin k)) : endomorphisms (language k) :=
  ⟨keep k A,keep_isEndomorphism k A⟩

theorem endomorphism_zero_unary (k : ℕ) (e : endomorphisms (language k)) (i : Fin k) :
    e.val 0=0 ∨ e.val 0=i.succ := by
  have h := (endomorphism_iff k e.val).mp e.property (.inl i) (fun _ => 0)
    (zero_in_table k (by have hi := i.isLt; omega) (.inl i))
  exact (mem_unary k i _).mp h

theorem endomorphism_positive (k : ℕ) (e : endomorphisms (language k)) (i : Fin k) :
    e.val i.succ=0 ∨ e.val i.succ=i.succ := by
  have h := (endomorphism_iff k e.val).mp e.property (.inl i) (fun _ => i.succ)
    ((mem_unary k i _).mpr (Or.inr rfl))
  exact (mem_unary k i _).mp h

theorem endomorphism_zero (k : ℕ) (hk : 1≤k) (e : endomorphisms (language k)) : e.val 0=0 := by
  by_contra hn
  have hp (i : Fin k) : e.val 0=i.succ := (endomorphism_zero_unary k e i).resolve_left hn
  have hvalue : (e.val 0).val=1 := by
    have h := congrArg Fin.val (hp ⟨0,by omega⟩)
    exact h
  have h := (endomorphism_iff k e.val).mp e.property (.inr (fun _ => 1)) (fun _ => 0)
    (zero_in_table k hk (.inr (fun _ => 1)))
  rcases (mem_clause k (fun _ => 1) _).mp h with hguard | ⟨_,j,hj⟩
  · exact hguard (fun i => hp i)
  · exact hj hvalue

noncomputable def kept (k : ℕ) (e : endomorphisms (language k)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => e.val i.succ=i.succ)

theorem endomorphism_eq_keep (k : ℕ) (hk : 1≤k) (e : endomorphisms (language k)) :
    e.val=keep k (kept k e) := by
  funext a
  cases a using Fin.cases with
  | zero => exact endomorphism_zero k hk e
  | succ i =>
    rcases endomorphism_positive k e i with hz | hi
    · have hne : e.val i.succ ≠ i.succ := by
        rw [hz]
        intro h
        have heq := congrArg Fin.val h
        simp at heq
      simp [kept,hne,hz]
    · simp [kept,hi]

theorem endomorphisms_exact (k : ℕ) (hk : 1≤k) (f : Domain k → Domain k) :
    IsEndomorphism (language k) f ↔ ∃ A : Finset (Fin k), f=keep k A := by
  constructor
  · intro h
    exact ⟨kept k ⟨f,h⟩,endomorphism_eq_keep k hk ⟨f,h⟩⟩
  · rintro ⟨A,rfl⟩
    exact keep_isEndomorphism k A

end ImpDichotomy.PrescribedThreshold
