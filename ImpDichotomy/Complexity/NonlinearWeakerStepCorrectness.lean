import ImpDichotomy.Complexity.NonlinearWeakerState

/-! # One actual combined nonlinear/all-weaker round, with only earlier program calls -/

namespace ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine

open Algebra Algorithm CSP.ScopedInstance ScopedSolverRecursion ScopedDomainUpdateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

theorem step_spec (domain : D≃Fin k) (w : (Fin m→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀rows : Fin m→c.scope→D,
      (∀i,rows i∈c.table) → (fun x => w (fun i => rows i x))∈c.table)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (hchild : EarlierCorrect w R P child) :
    StateSpec P w (step (R := R) domain w child raw) := by
  let pre := NonlinearPreprocessingMachine.run (R := R) domain w child raw
  obtain ⟨hpre,hhalt⟩ := NonlinearPreprocessingMachine.run_spec_unconditional domain w hw hr
    P hcard raw hraw hclosed htables child hchild.strictMax
  obtain ⟨B,hrep,hsub,hSAT,hreject,_,hterminal⟩ := hpre
  change StateSpec P w (if pre.1 then pre else afterTerminal (R := R) w child pre.2.2)
  by_cases hp : pre.1=true
  · rw [if_pos hp]
    refine ⟨B,hrep,hsub,hSAT,hreject,?_,?_⟩
    · intro hf
      exact Bool.noConfusion (hp.symm.trans hf)
    · intro hf
      exact Bool.noConfusion (hp.symm.trans hf)
  · rw [if_neg hp]
    have hpf : pre.1=false := Bool.eq_false_iff.mpr hp
    have hstop : pre.2.1=false := hhalt.resolve_left hp
    have hterm : NonlinearPreprocessingMachine.Terminal P B := hterminal hpf hstop
    have htermParts := hterm
    obtain ⟨hone,hcycle,hirr,hne,hfeasible,hnonlinear,hlinear⟩ := htermParts
    let Q := P.withDomains B.domains
    have hneTyped : ∀x : Q.vars,(B.domains x.val).Nonempty := fun x => hne x.val x.property
    have hchildQ : EarlierCorrect w R Q child := earlierCorrect_withDomains P B.domains hsub child hchild
    change StateSpec P w (if emptyConstraints pre.2.2 then stop pre.2.2 else weaker (R := R) w child pre.2.2)
    by_cases hempty : emptyConstraints pre.2.2=true
    · rw [if_pos hempty]
      have hconstraints : P.constraints=[] := (emptyConstraints_iff Q pre.2.2 hrep).mp hempty
      refine ⟨B,hrep,hsub,hSAT,?_,?_,?_⟩
      · intro hbad
        cases hbad
      · intro _ hbad
        cases hbad
      · intro _ _
        exact ⟨hterm,allWeakerSubdirect_of_empty_constraints P B hconstraints hneTyped⟩
    · rw [if_neg hempty]
      have hconstraints : Q.constraints≠[] := fun h => hempty ((emptyConstraints_iff Q pre.2.2 hrep).mpr h)
      have hcheck := CheckWeakerInstanceMachine.check_spec hw.1.1 Q hone hconstraints
        (hcard.withDomains B.domains) B.closed hneTyped pre.2.2 hrep child
        (fun T rawT hearlier hgood hrawT => hchildQ n T rawT hgood hrawT hearlier)
      let checked := CheckWeakerInstanceMachine.check (R := R) w child pre.2.2
      change StateSpec P w (false,checked)
      by_cases hc : checked.1=true
      · obtain ⟨x,support,hsupport,hclosedSupport,hrepSupport,hsolutions,hmass⟩ := hcheck.2 hc
        let C : ClosedDomains (X := Fin n) w :=
          ⟨updatedDomains Q x.val support,updatedDomains_isSubuniverse Q x.val support w B.closed hclosedSupport⟩
        have hCsub : ∀y,C.domains y⊆P.domains y :=
          fun y => (updatedDomains_subset Q x.val support hsupport.1 y).trans (hsub y)
        have hCSAT : (P.withDomains C.domains).Solutions.Nonempty ↔ P.Solutions.Nonempty := by
          change (Q.withDomains (updatedDomains Q x.val support)).Solutions.Nonempty ↔ _
          rw [hsolutions]
          exact hSAT
        refine ⟨C,hrepSupport,hCsub,hCSAT,?_,?_,?_⟩
        · intro hbad
          cases hbad
        · intro _ _
          exact hmass.trans_le (Finset.sum_le_sum (fun y _ => Finset.card_le_card (hsub y)))
        · intro _ hbad
          exact Bool.noConfusion (hc.symm.trans hbad)
      · have hcf : checked.1=false := Bool.eq_false_iff.mpr hc
        obtain ⟨hunchanged,hSD⟩ := hcheck.1 hcf
        have heq : checked=(false,pre.2.2) := Prod.ext hcf hunchanged
        rw [heq]
        refine ⟨B,hrep,hsub,hSAT,?_,?_,?_⟩
        · intro hbad
          cases hbad
        · intro _ hbad
          cases hbad
        · intro _ _
          exact ⟨hterm,hSD⟩

end ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine
