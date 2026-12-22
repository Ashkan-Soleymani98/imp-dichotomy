import ImpDichotomy.ThresholdAlternatingSpan
import ImpDichotomy.ThresholdNonTaylor
import ImpDichotomy.Complexity.DegreeClassification
import ImpDichotomy.Complexity.AllSatisfiableCSP

/-! # Exact prescribed thresholds and unconditional hardness examples -/

namespace ImpDichotomy.PrescribedThreshold

open scoped Classical BigOperators
open Complexity

def label (k : ℕ) (a : Domain k) : ℚ := a.val

theorem label_injective (k : ℕ) : Function.Injective (label k) := by
  intro a b h
  change (a.val : ℚ)=(b.val : ℚ) at h
  apply Fin.ext
  exact_mod_cast h

theorem satisfiability_inP (k : ℕ) (hk : 1≤k) :
    InP (CSPBinary.satisfiabilityLanguage (language k)) :=
  CSPBinary.satisfiability_inP_of_all_inputs_satisfiable (language k)
    (fun q => every_instance_satisfiable k hk q.instance)

theorem covered_iff_proper_keep (k : ℕ) (hk : 1≤k) (e : endomorphisms (language k)) :
    Covered (language k) e ↔ ∃ A : Finset (Fin k), A≠Finset.univ ∧ e.val=keep k A := by
  constructor
  · intro he
    refine ⟨kept k e,?_,endomorphism_eq_keep k hk e⟩
    intro hfull
    have hfunc : e.val=id := by
      rw [endomorphism_eq_keep k hk e,hfull]
      exact funext (keep_univ k)
    apply not_hasTaylor k hk
    apply hasTaylor_of_injective_covered (language k) e he
    rw [hfunc]
    exact Function.injective_id
  · rintro ⟨A,hA,hfunc⟩
    have heq : e=keepEndomorphism k A := Subtype.ext hfunc
    rw [heq]
    exact proper_keep_covered k A hA

noncomputable def positiveExponent (k : ℕ) : Domain k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a : Domain k => if a.val=0 then 0 else 1)

@[simp] theorem positiveExponent_apply (k : ℕ) (a : Domain k) :
    positiveExponent k a = if a.val=0 then 0 else 1 := by simp [positiveExponent]

theorem positiveExponent_degree (k : ℕ) : (positiveExponent k).sum (fun _ n => n)=k := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_succ]
  simp

noncomputable def positiveMonomial (k : ℕ) : BoundedMonomial (Domain k) k :=
  ⟨positiveExponent k,by rw [positiveExponent_degree]⟩

theorem positive_evaluation_identity_ne_zero (k : ℕ) :
    evaluationVector k (label k) id (positiveMonomial k)≠0 := by
  have hp : (∏ j : Fin k,((j.val+1 : ℕ) : ℚ))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact Nat.cast_ne_zero.mpr (by omega)
  change (positiveExponent k).prod (fun a n => (label k a)^n)≠0
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_succ]
  simpa [label] using hp

theorem positive_evaluation_proper_keep_zero (k : ℕ) (A : Finset (Fin k)) (hA : A≠Finset.univ) :
    evaluationVector k (label k) (keep k A) (positiveMonomial k)=0 := by
  obtain ⟨j,hj⟩ : ∃ j : Fin k,j∉A := by
    by_contra hn
    apply hA
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    by_contra hj
    exact hn ⟨j,hj⟩
  change (positiveExponent k).prod (fun a n => (label k (keep k A a))^n)=0
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply Finset.prod_eq_zero (Finset.mem_univ j.succ)
  simp [label,keep_succ,hj]

theorem not_spanCondition_at (k : ℕ) (hk : 1≤k) : ¬SpanCondition (language k) k (label k) := by
  let L : (BoundedMonomial (Domain k) k → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (positiveMonomial k)
  have hker : coveredEvaluationSpace (language k) k (label k) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨A,hA,hfunc⟩ := (covered_iff_proper_keep k hk e).mp he
    change evaluationVector k (label k) e.val (positiveMonomial k)=0
    rw [hfunc]
    exact positive_evaluation_proper_keep_zero k A hA
  intro hspan
  have hz : evaluationVector k (label k) id (positiveMonomial k)=0 := hker hspan
  exact positive_evaluation_identity_ne_zero k hz

theorem spanCondition_iff (k : ℕ) (hk : 1≤k) (d : ℕ) :
    SpanCondition (language k) d (label k) ↔ d<k := by
  constructor
  · intro h
    by_contra hn
    exact not_spanCondition_at k hk (spanCondition_mono (language k) (label k) (Nat.le_of_not_gt hn) h)
  · intro hd
    exact spanCondition_below k d hd (label k)

theorem threshold_eq (k : ℕ) (hk : 1≤k) : degreeThreshold (language k) (label k)=(k : WithTop ℕ) := by
  have hex : ∃ d : ℕ,¬SpanCondition (language k) d (label k) := ⟨k,not_spanCondition_at k hk⟩
  rw [degreeThreshold,dif_pos hex]
  congr 1
  apply (Nat.find_eq_iff hex).mpr
  refine ⟨not_spanCondition_at k hk,?_⟩
  intro d hd hnot
  exact hnot (spanCondition_below k d hd (label k))

theorem generated_coNPComplete_at_or_above (k : ℕ) (hk : 1≤k) (d : ℕ) (hd : k≤d) :
    CoNPComplete (BinaryInput.generatedMembershipLanguage (language k) d (label k)) :=
  NegativeDichotomy.spanFailure_generated_coNPComplete (language k) d (Equiv.refl (Fin (k+1)))
    (label k) (label_injective k) (fun h => (Nat.not_lt_of_ge hd) ((spanCondition_iff k hk d).mp h))

theorem generated_inP_below (hCSP : DegreeClassification.TaylorCSPTractable)
    (k : ℕ) (d : ℕ) (hd : d<k) : InP (BinaryInput.generatedMembershipLanguage (language k) d (label k)) :=
  SpanConditionMachine.generatedMembership_inP_of_taylorCSP_inP (language k) (label k) (label_injective k)
    (spanCondition_below k d hd (label k)) hCSP

end ImpDichotomy.PrescribedThreshold
