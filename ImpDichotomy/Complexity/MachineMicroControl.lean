import ImpDichotomy.Complexity.MachineMicroExecution

/-!
# The actual finite control and alphabet of primitive verifier execution

Every primitive program counter is a subtree of a fixed original statement
or the halted counter. Both control and per-stack letter carriers are
therefore genuine finite types. The original finite reachable alphabet
also contains every letter of every intermediate primitive execution.
-/

namespace ImpDichotomy.Complexity.TM2Micro

open Turing
open scoped Classical

section Statements

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} [Fintype σ]

theorem pushedLetters_of_substatement {q r : TM2.Stmt Γ Λ σ} (hq : q ∈ TM2.stmts₁ r) :
    FiniteReachableAlphabet.pushedLetters q ⊆ FiniteReachableAlphabet.pushedLetters r := by
  induction r with
  | push k f r ih =>
      simp only [TM2.stmts₁, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact Finset.Subset.refl _
      · exact (ih hq).trans Finset.subset_union_right
  | peek k f r ih | pop k f r ih | load f r ih =>
      simp only [TM2.stmts₁, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact Finset.Subset.refl _
      · exact ih hq
  | branch f r s ihr ihs =>
      simp only [TM2.stmts₁, Finset.mem_insert, Finset.mem_union] at hq
      rcases hq with rfl | hq | hq
      · exact Finset.Subset.refl _
      · exact (ihr hq).trans Finset.subset_union_left
      · exact (ihs hq).trans Finset.subset_union_right
  | goto f =>
      have heq : q = TM2.Stmt.goto f := Finset.mem_singleton.mp hq
      subst q
      exact Finset.Subset.refl _
  | halt =>
      have heq : q = TM2.Stmt.halt := Finset.mem_singleton.mp hq
      subst q
      exact Finset.Subset.refl _

end Statements

noncomputable def controls (tm : FinTM2) : Finset (Option tm.Stmt) := by
  letI := tm.ΛFin
  exact TM2.stmts tm.m Finset.univ

def Control (tm : FinTM2) := {pc : Option tm.Stmt // pc ∈ controls tm}

noncomputable instance controlFintype (tm : FinTM2) : Fintype (Control tm) :=
  Fintype.ofEquiv (controls tm) (Equiv.refl _)

theorem halted_control (tm : FinTM2) : none ∈ controls tm :=
  Finset.none_mem_insertNone

theorem root_control (tm : FinTM2) (l : tm.Λ) : some (tm.m l) ∈ controls tm := by
  letI := tm.ΛFin
  exact Finset.some_mem_insertNone.mpr
    (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, TM2.stmts₁_self⟩)

theorem substatement_control (tm : FinTM2) {q r : tm.Stmt} (hq : q ∈ TM2.stmts₁ r)
    (hr : some r ∈ controls tm) : some q ∈ controls tm :=
  TM2.stmts_trans hq hr

theorem pushedLetters_of_control (tm : FinTM2) (q : tm.Stmt) (hq : some q ∈ controls tm) :
    letI := tm.σFin
    FiniteReachableAlphabet.pushedLetters q ⊆ FiniteReachableAlphabet.alphabet tm := by
  letI := tm.σFin
  letI := tm.ΛFin
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp (Finset.some_mem_insertNone.mp hq)
  exact (pushedLetters_of_substatement hl).trans (FiniteReachableAlphabet.pushedLetters_subset tm l)

theorem embed_control (tm : FinTM2) (c : tm.Cfg) : (embed tm.m c).l ∈ controls tm := by
  cases hl : c.l with
  | none => simpa only [embed, hl, Option.map_none] using halted_control tm
  | some l => simpa only [embed, hl, Option.map_some] using root_control tm l

theorem step_control (tm : FinTM2) (c : Cfg tm.Γ tm.Λ tm.σ)
    (hc : c.l ∈ controls tm) : (step tm.m c).l ∈ controls tm := by
  rcases c with ⟨label,v,S⟩
  cases label with
  | none => exact halted_control tm
  | some q =>
    cases q with
    | push k f q | peek k f q | pop k f q | load f q =>
        exact substatement_control tm (Finset.mem_insert_of_mem TM2.stmts₁_self) hc
    | branch f q r =>
        cases hf : f v
        · simpa only [step, hf, Bool.false_eq_true, if_false] using
            substatement_control tm
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self)) hc
        · simpa only [step, hf, if_true] using
            substatement_control tm
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self)) hc
    | goto f => exact root_control tm (f v)
    | halt => exact halted_control tm

theorem step_letters (tm : FinTM2) (c : Cfg tm.Γ tm.Λ tm.σ)
    (hcontrol : c.l ∈ controls tm)
    (hc : FiniteReachableAlphabet.Legal (FiniteReachableAlphabet.alphabet tm) c.stk) :
    FiniteReachableAlphabet.Legal (FiniteReachableAlphabet.alphabet tm) (step tm.m c).stk := by
  letI := tm.σFin
  rcases c with ⟨label,v,S⟩
  cases label with
  | none => exact hc
  | some q =>
    cases q with
    | push j f q =>
        intro k a ha
        by_cases hk : k = j
        · subst k
          simp only [step, Function.update_self, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact pushedLetters_of_control tm _ hcontrol
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
          · exact hc j a ha
        · exact hc k a (by simpa only [step, Function.update_of_ne hk] using ha)
    | pop j f q =>
        intro k a ha
        by_cases hk : k = j
        · subst k
          exact hc j a (List.mem_of_mem_tail (by simpa only [step, Function.update_self] using ha))
        · exact hc k a (by simpa only [step, Function.update_of_ne hk] using ha)
    | peek k f q | load f q | branch f q r | goto f | halt => exact hc

theorem run_control (tm : FinTM2) (n : ℕ) (c : Cfg tm.Γ tm.Λ tm.σ) (hc : c.l ∈ controls tm) :
    (run tm.m n c).l ∈ controls tm := by
  induction n with
  | zero => exact hc
  | succ n ih =>
      rw [run, Function.iterate_succ_apply']
      exact step_control tm (run tm.m n c) ih

theorem run_letters (tm : FinTM2) (n : ℕ) (c : Cfg tm.Γ tm.Λ tm.σ)
    (hcontrol : c.l ∈ controls tm)
    (hc : FiniteReachableAlphabet.Legal (FiniteReachableAlphabet.alphabet tm) c.stk) :
    FiniteReachableAlphabet.Legal (FiniteReachableAlphabet.alphabet tm) (run tm.m n c).stk := by
  induction n with
  | zero => exact hc
  | succ n ih =>
      rw [run, Function.iterate_succ_apply']
      exact step_letters tm (run tm.m n c) (run_control tm n c hcontrol) ih

theorem input_run_control (tm : FinTM2) (input : List (tm.Γ tm.k₀)) (n : ℕ) :
    (run tm.m n (embed tm.m (initList tm input))).l ∈ controls tm :=
  run_control tm n _ (embed_control tm _)

theorem input_run_letters (tm : FinTM2) (input : List (tm.Γ tm.k₀)) (n : ℕ) :
    FiniteReachableAlphabet.Legal (FiniteReachableAlphabet.alphabet tm)
      (run tm.m n (embed tm.m (initList tm input))).stk :=
  run_letters tm n _ (embed_control tm _) (FiniteReachableAlphabet.init_legal tm input)

end ImpDichotomy.Complexity.TM2Micro
