import ImpDichotomy.Complexity.MachineComposition

/-!
# Actual finite reachable alphabets of the bundled TM2 model

Internal stack types in `FinTM2` need not be finite. Their reachable letters
are nevertheless contained in a fixed finite set: input letters and images
of the finitely many push instructions on the finite internal state space.
This supplies the real finite alphabet needed for bounded Boolean
simulation, without silently imposing an extra machine-model restriction.
-/

namespace ImpDichotomy.Complexity.FiniteReachableAlphabet

open Turing
open scoped Classical

section Statements

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} [Fintype σ]

noncomputable def pushedLetters : TM2.Stmt Γ Λ σ → Finset (Sigma Γ)
  | .push k f q => (Finset.univ.image (fun v : σ => (⟨k, f v⟩ : Sigma Γ))) ∪ pushedLetters q
  | .peek _ _ q | .pop _ _ q | .load _ q => pushedLetters q
  | .branch _ q r => pushedLetters q ∪ pushedLetters r
  | .goto _ | .halt => ∅

def Legal (allowed : Finset (Sigma Γ)) (stk : ∀ k, List (Γ k)) : Prop :=
  ∀ k a, a ∈ stk k → (⟨k, a⟩ : Sigma Γ) ∈ allowed

theorem stepAux_legal (allowed : Finset (Sigma Γ)) (q : TM2.Stmt Γ Λ σ)
    (hq : pushedLetters q ⊆ allowed) (v : σ) (stk : ∀ k, List (Γ k))
    (hlegal : Legal allowed stk) : Legal allowed (TM2.stepAux q v stk).stk := by
  classical
  induction q generalizing v stk with
  | push j f q ih =>
      apply ih (Finset.Subset.trans Finset.subset_union_right hq) v
      intro k a ha
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hq (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
        · exact hlegal j a ha
      · exact hlegal k a (by simpa only [Function.update_of_ne hk] using ha)
  | peek j f q ih => exact ih hq (f v (stk j).head?) stk hlegal
  | pop j f q ih =>
      apply ih hq (f v (stk j).head?)
      intro k a ha
      by_cases hk : k = j
      · subst k
        exact hlegal j a (List.mem_of_mem_tail (by simpa only [Function.update_self] using ha))
      · exact hlegal k a (by simpa only [Function.update_of_ne hk] using ha)
  | load f q ih => exact ih hq (f v) stk hlegal
  | branch f q r ihq ihr =>
      cases hv : f v
      · simpa only [TM2.stepAux, hv, cond_false] using
          ihr (Finset.Subset.trans Finset.subset_union_right hq) v stk hlegal
      · simpa only [TM2.stepAux, hv, cond_true] using
          ihq (Finset.Subset.trans Finset.subset_union_left hq) v stk hlegal
  | goto f => exact hlegal
  | halt => exact hlegal

end Statements

noncomputable def alphabet (tm : FinTM2) : Finset (Sigma tm.Γ) := by
  classical
  letI := tm.ΛFin
  letI := tm.σFin
  letI := tm.Γk₀Fin
  exact (Finset.univ.biUnion (fun l : tm.Λ => pushedLetters (tm.m l))) ∪
    (Finset.univ.image (fun a : tm.Γ tm.k₀ => (⟨tm.k₀, a⟩ : Sigma tm.Γ)))

theorem pushedLetters_subset (tm : FinTM2) (l : tm.Λ) :
    letI := tm.σFin
    pushedLetters (tm.m l) ⊆ alphabet tm := by
  classical
  letI := tm.ΛFin
  letI := tm.σFin
  letI := tm.Γk₀Fin
  intro a ha
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ha⟩)

/-- A genuine finite carrier for each reachable stack alphabet. -/
def Letter (tm : FinTM2) (k : tm.K) := {a : tm.Γ k // (⟨k, a⟩ : Sigma tm.Γ) ∈ alphabet tm}

instance letterFinite (tm : FinTM2) (k : tm.K) : Finite (Letter tm k) := by
  classical
  apply Finite.of_injective (fun a : Letter tm k =>
    (⟨(⟨k, a.val⟩ : Sigma tm.Γ), a.property⟩ : alphabet tm))
  intro a b h
  exact Subtype.ext (sigma_mk_injective (congrArg Subtype.val h))

noncomputable instance letterFintype (tm : FinTM2) (k : tm.K) : Fintype (Letter tm k) :=
  Fintype.ofFinite _

def encodeStacks (tm : FinTM2) (stk : ∀ k, List (tm.Γ k)) (hc : Legal (alphabet tm) stk) :
    ∀ k, List (Letter tm k) :=
  fun k => (stk k).attach.map (fun a => ⟨a.val, hc k a.val a.property⟩)

theorem encodeStacks_decode (tm : FinTM2) (stk : ∀ k, List (tm.Γ k))
    (hc : Legal (alphabet tm) stk) (k : tm.K) :
    ((encodeStacks tm stk hc k).map Subtype.val) = stk k := by
  simp [encodeStacks, List.map_map]

theorem init_legal (tm : FinTM2) (input : List (tm.Γ tm.k₀)) :
    Legal (alphabet tm) (initList tm input).stk := by
  classical
  letI := tm.ΛFin
  letI := tm.σFin
  letI := tm.Γk₀Fin
  intro k a ha
  by_cases hk : k = tm.k₀
  · subst k
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
  · have hempty : (initList tm input).stk k = [] := by simp [initList, hk]
    rw [hempty] at ha
    exact False.elim (List.not_mem_nil ha)

theorem step_legal (tm : FinTM2) (a b : tm.Cfg) (h : tm.step a = some b)
    (ha : Legal (alphabet tm) a.stk) : Legal (alphabet tm) b.stk := by
  letI := tm.σFin
  rcases a with ⟨label, v, stk⟩
  cases label with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    have hb : TM2.stepAux (tm.m l) v stk = b := Option.some.inj h
    rw [← hb]
    exact stepAux_legal (alphabet tm) (tm.m l) (pushedLetters_subset tm l) v stk ha

/-- Halted configurations repeat, as required for a fixed-size tableau. -/
def paddedStep (tm : FinTM2) (c : tm.Cfg) : tm.Cfg := (tm.step c).getD c

theorem paddedStep_legal (tm : FinTM2) (c : tm.Cfg) (hc : Legal (alphabet tm) c.stk) :
    Legal (alphabet tm) (paddedStep tm c).stk := by
  cases hs : tm.step c with
  | none => simpa only [paddedStep, hs, Option.getD_none] using hc
  | some d => simpa only [paddedStep, hs, Option.getD_some] using step_legal tm c d hs hc

theorem paddedStep_stack_length (tm : FinTM2) (c : tm.Cfg) (k : tm.K) :
    ((paddedStep tm c).stk k).length ≤ (c.stk k).length + MachineComposition.pushBound tm := by
  cases hs : tm.step c with
  | none => simpa only [paddedStep, hs, Option.getD_none] using Nat.le_add_right (c.stk k).length _
  | some d => simpa only [paddedStep, hs, Option.getD_some] using MachineComposition.machine_step_stack_length tm c d hs k

def run (tm : FinTM2) (steps : ℕ) (c : tm.Cfg) : tm.Cfg := (paddedStep tm)^[steps] c

theorem paddedStep_of_halt (tm : FinTM2) (c : tm.Cfg) (hc : tm.step c = none) :
    paddedStep tm c = c := by simp only [paddedStep, hc, Option.getD_none]

theorem run_of_halt (tm : FinTM2) (steps : ℕ) (c : tm.Cfg) (hc : tm.step c = none) :
    run tm steps c = c := by
  induction steps with
  | zero => rfl
  | succ t ih =>
      rw [run, Function.iterate_succ_apply']
      change paddedStep tm (run tm t c) = c
      rw [ih, paddedStep_of_halt tm c hc]

theorem run_legal (tm : FinTM2) (steps : ℕ) (c : tm.Cfg) (hc : Legal (alphabet tm) c.stk) :
    Legal (alphabet tm) (run tm steps c).stk := by
  induction steps with
  | zero => exact hc
  | succ t ih =>
      simpa only [run, Function.iterate_succ_apply'] using paddedStep_legal tm (run tm t c) ih

theorem run_stack_length (tm : FinTM2) (steps : ℕ) (c : tm.Cfg) (k : tm.K) :
    ((run tm steps c).stk k).length ≤ (c.stk k).length + steps * MachineComposition.pushBound tm := by
  induction steps with
  | zero => simp [run]
  | succ t ih =>
      have h := paddedStep_stack_length tm (run tm t c) k
      simp only [run, Function.iterate_succ_apply']
      have hb := h.trans (Nat.add_le_add_right ih _)
      simpa only [Nat.succ_mul, Nat.add_assoc] using hb

theorem input_run_legal (tm : FinTM2) (input : List (tm.Γ tm.k₀)) (steps : ℕ) :
    Legal (alphabet tm) (run tm steps (initList tm input)).stk :=
  run_legal tm steps (initList tm input) (init_legal tm input)

end ImpDichotomy.Complexity.FiniteReachableAlphabet
