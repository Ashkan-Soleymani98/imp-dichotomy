import ImpDichotomy.Complexity.ScopedReductionStepSemantics

/-! # Correctness, strict progress and operation closure of the actual full step -/

namespace ImpDichotomy.Complexity.ScopedReductionStepMachine

open Algorithm Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

theorem maxDomainSize_withDomains_le (P : CSP.ScopedInstance (Fin n) D) (A : CSP.Domains (Fin n) D)
    (hA : ∀x,A x⊆P.domains x) : (P.withDomains A).maxDomainSize≤P.maxDomainSize := by
  apply Finset.sup_le
  intro x hx
  exact (Finset.card_le_card (hA x)).trans (Finset.le_sup (f := fun x => (P.domains x).card) hx)

theorem StateSpec.lift (P : CSP.ScopedInstance (Fin n) D) (A : CSP.Domains (Fin n) D)
    (hA : ∀x,A x⊆P.domains x) (hsol : (P.withDomains A).Solutions=P.Solutions)
    (w : (Fin m → D) → D) (output : Result (D := D)) (h : StateSpec (P.withDomains A) w output) :
    StateSpec P w output := by
  obtain ⟨B,hrep,hsub,hsolB,hclosed,hreject,hchange,hterminal⟩:=h
  refine ⟨B,hrep,fun x => (hsub x).trans (hA x),hsolB.trans hsol,hclosed,?_,?_,hterminal⟩
  · intro hr hP
    apply hreject hr
    rw [hsol]
    exact hP
  · intro hr hc
    have hm : CSP.domainMass A≤CSP.domainMass P.domains :=
      Finset.sum_le_sum (fun x _ => Finset.card_le_card (hA x))
    exact (hchange hr hc).trans_le hm

theorem step_spec (domain : D ≃ Fin k) (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m → c.scope → D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions)) :
    StateSpec P w (step (R := R) domain w solve raw) := by
  let A := ScopedArcNormalizationMachine.normalizedDomains P hcard
  let Q := P.withDomains A
  have hsub : ∀x,A x⊆P.domains x := ScopedArcNormalizationMachine.normalizedDomains_subset P hcard
  have hsol : Q.Solutions=P.Solutions := ScopedArcNormalizationMachine.normalize_solutions_eq P hcard
  have hrep : ScopedInstanceMachine.Represents Q (ScopedArcNormalizationMachine.normalize (R := R) raw).2.1 :=
    ScopedArcNormalizationMachine.normalize_represents P hcard raw hraw
  have hAclosed : ∀x,IsSubuniverse w (A x : Set D) :=
    ScopedArcNormalizationMachine.normalizedDomains_isSubuniverse P hcard w hclosed htables
  by_cases hr : (ScopedArcNormalizationMachine.normalize (R := R) raw).1=true
  · simp only [step,hr,if_true]
    refine ⟨A,hrep,hsub,hsol,hAclosed,?_,?_,?_⟩
    · intro _
      exact ScopedArcNormalizationMachine.normalize_rejection_sound P hcard raw hraw hr
    · intro h
      cases h
    · intro h
      cases h
  · have hrf : (ScopedArcNormalizationMachine.normalize (R := R) raw).1=false := Bool.eq_false_iff.mpr hr
    have hQone : Q.IsOneConsistent := ScopedArcNormalizationMachine.normalize_oneConsistent P hcard
    have hQnonempty : Q.NonemptyDomains := ScopedArcNormalizationMachine.normalize_nonreject_nonempty P hcard raw hraw hrf
    have hQfeasible : Q.ConstraintsFeasible := ScopedArcNormalizationMachine.normalize_nonreject_feasible P hcard raw hraw hrf
    have hmax : Q.maxDomainSize≤P.maxDomainSize := maxDomainSize_withDomains_le P A hsub
    have hafter := afterCycle_spec domain w hw Q (hcard.withDomains A) hQone hQnonempty hQfeasible
      (ScopedArcNormalizationMachine.normalize (R := R) raw).2.1 hrep hAclosed htables solve
      (fun q rawQ hs hb hd ht he => hIH q rawQ (hs.trans_le hmax) hb hd ht he)
    have hlift := StateSpec.lift P A hsub hsol w _ hafter
    simpa only [step,hrf,Bool.false_eq_true,if_false] using hlift

end ImpDichotomy.Complexity.ScopedReductionStepMachine
