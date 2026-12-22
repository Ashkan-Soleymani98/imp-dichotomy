import ImpDichotomy.ThresholdTaylorCovers
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # The exact low-degree alternating reconstruction for prescribed thresholds -/

namespace ImpDichotomy.PrescribedThreshold

open scoped Classical BigOperators

theorem omitted_positive_coordinate (k d : ℕ) (hd : d<k) (α : BoundedMonomial (Domain k) d) :
    ∃ j : Fin k, α.val j.succ=0 := by
  by_contra hn
  have hpos (j : Fin k) : 1≤α.val j.succ := by
    have hne : α.val j.succ≠0 := by
      intro hz
      exact hn ⟨j,hz⟩
    omega
  have hsum : k≤∑ j : Fin k,α.val j.succ := by
    calc
      k = ∑ _ : Fin k,1 := by simp
      _ ≤ ∑ j : Fin k,α.val j.succ := Finset.sum_le_sum (fun j _ => hpos j)
  have hdeg := α.property
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_succ] at hdeg
  omega

theorem keep_insert_agrees_except (k : ℕ) (A : Finset (Fin k)) (j : Fin k) (a : Domain k)
    (hne : a≠j.succ) : keep k (insert j A) a=keep k A a := by
  cases a using Fin.cases with
  | zero => rfl
  | succ i =>
    have hij : i≠j := by intro h; exact hne (congrArg Fin.succ h)
    simp [keep_succ,hij]

theorem evaluation_keep_insert (k d : ℕ) (label : Domain k → ℚ) (A : Finset (Fin k))
    (j : Fin k) (α : BoundedMonomial (Domain k) d) (hj : α.val j.succ=0) :
    evaluationVector d label (keep k (insert j A)) α = evaluationVector d label (keep k A) α := by
  apply Finset.prod_congr rfl
  intro a ha
  have hne : a≠j.succ := by
    intro h
    subst a
    exact (Finsupp.mem_support_iff.mp ha) hj
  dsimp only
  rw [keep_insert_agrees_except k A j a hne]

theorem alternating_powerset_sum_zero {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (f : Finset I → ℚ) (h : ∀ A, f (insert j A)=f A) :
    ∑ A ∈ (Finset.univ : Finset I).powerset,(-1 : ℚ)^A.card*f A = 0 := by
  rw [← Finset.insert_erase (Finset.mem_univ j),
    Finset.sum_powerset_insert (Finset.notMem_erase j Finset.univ)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro A hA
  have hjA : j∉A := by
    intro hj
    exact Finset.notMem_erase j Finset.univ ((Finset.mem_powerset.mp hA) hj)
  rw [Finset.card_insert_of_not_mem hjA,pow_succ,h A]
  ring

theorem alternating_evaluation_sum_zero (k d : ℕ) (hd : d<k) (label : Domain k → ℚ) :
    ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℚ)^A.card • evaluationVector d label (keep k A) = 0 := by
  funext α
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  obtain ⟨j,hj⟩ := omitted_positive_coordinate k d hd α
  exact alternating_powerset_sum_zero j (fun A => evaluationVector d label (keep k A) α)
    (fun A => evaluation_keep_insert k d label A j α hj)

theorem spanCondition_below (k d : ℕ) (hd : d<k) (label : Domain k → ℚ) :
    SpanCondition (language k) d label := by
  let U : Finset (Finset (Fin k)) := Finset.univ.powerset
  let S := coveredEvaluationSpace (language k) d label
  let f : Finset (Fin k) → (BoundedMonomial (Domain k) d → ℚ) :=
    fun A => (-1 : ℚ)^A.card • evaluationVector d label (keep k A)
  have hsum_mem : ∑ A ∈ U.erase Finset.univ,f A ∈ S := by
    apply S.sum_mem
    intro A hA
    have hproper : A≠Finset.univ := (Finset.mem_erase.mp hA).1
    apply S.smul_mem
    exact Submodule.subset_span ⟨keepEndomorphism k A,proper_keep_covered k A hproper,rfl⟩
  have hzero : (∑ A ∈ U.erase Finset.univ,f A)+f Finset.univ=0 := by
    rw [Finset.sum_erase_add U f (by simp [U])]
    exact alternating_evaluation_sum_zero k d hd label
  have hlast : f Finset.univ∈S := by
    have heq : f Finset.univ= -(∑ A ∈ U.erase Finset.univ,f A) := by
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hzero)
    rw [heq]
    exact S.neg_mem hsum_mem
  have hnonzero : (-1 : ℚ)^k≠0 := pow_ne_zero k (by norm_num)
  have hscaled := S.smul_mem ((-1 : ℚ)^k)⁻¹ hlast
  have hkeep : keep k Finset.univ=id := funext (keep_univ k)
  change evaluationVector d label id∈S
  simpa only [f,Finset.card_univ,Fintype.card_fin,hkeep,smul_smul,
    inv_mul_cancel₀ hnonzero,one_smul] using hscaled

end ImpDichotomy.PrescribedThreshold
