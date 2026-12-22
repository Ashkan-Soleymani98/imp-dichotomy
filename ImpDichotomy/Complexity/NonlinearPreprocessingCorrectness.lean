import ImpDichotomy.Complexity.MachineNonlinearPreprocessing
import ImpDichotomy.Complexity.NonlinearDomainStepLocalChoice
import ImpDichotomy.Complexity.ScopedReductionIterationCorrectness
import ImpDichotomy.CSP.LocalNonlinearFromConnectedSteps

/-!
# Finite-mass convergence to the actual guarded linear phase

Nonlinear restriction preserves existence of solutions. It can discard
particular original solutions, so the invariant deliberately uses SAT
equivalence. Correctness of recursive calls is required only for literal
strictly-smaller represented compatible inputs. The remaining source-nine
connected-cover construction is an explicit mathematical premise.
-/

namespace ImpDichotomy.Complexity.NonlinearPreprocessingMachine

open Algebra Algorithm CSP.AlgebraicReductions CSP.ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

def Terminal (P : CSP.ScopedInstance (Fin n) D) {w : (Fin m→D)→D}
    (B : ClosedDomains (X := Fin n) w) : Prop :=
  (P.withDomains B.domains).IsOneConsistent ∧ (P.withDomains B.domains).IsCycleConsistent ∧
  (P.withDomains B.domains).IsIrreducible ∧ (P.withDomains B.domains).NonemptyDomains ∧
  (P.withDomains B.domains).ConstraintsFeasible ∧
  (∀x∈P.vars,NoProperBinaryAbsorber (B.operation x) ∧ NoProperCenter (B.operation x)) ∧
  ∀x∈P.vars,1<(B.domains x).card → linearKernel (B.operation x)≠⊤

def StateSpec (P : CSP.ScopedInstance (Fin n) D) (w : (Fin m→D)→D) (output : State (D := D)) : Prop :=
  ∃B : ClosedDomains (X := Fin n) w,
    ScopedInstanceMachine.Represents (P.withDomains B.domains) output.2.2 ∧
    (∀x,B.domains x⊆P.domains x) ∧
    ((P.withDomains B.domains).Solutions.Nonempty ↔ P.Solutions.Nonempty) ∧
    (output.1=true → ¬P.Solutions.Nonempty) ∧
    (output.1=false → output.2.1=true → CSP.domainMass B.domains<CSP.domainMass P.domains) ∧
    (output.1=false → output.2.1=false → Terminal P B)

theorem StateSpec.lift (P : CSP.ScopedInstance (Fin n) D) (A : CSP.Domains (Fin n) D)
    (hA : ∀x,A x⊆P.domains x)
    (hSAT : (P.withDomains A).Solutions.Nonempty ↔ P.Solutions.Nonempty)
    (w : (Fin m→D)→D) (output : State (D := D)) (h : StateSpec (P.withDomains A) w output) :
    StateSpec P w output := by
  obtain ⟨B,hrep,hsub,hsol,hreject,hchange,hterminal⟩ := h
  refine ⟨B,hrep,fun x => (hsub x).trans (hA x),hsol.trans hSAT,?_,?_,hterminal⟩
  · intro hr hs
    exact hreject hr (hSAT.mpr hs)
  · intro hr hc
    have hm : CSP.domainMass A≤CSP.domainMass P.domains :=
      Finset.sum_le_sum (fun x _ => Finset.card_le_card (hA x))
    exact (hchange hr hc).trans_le hm

theorem step_spec (domain : D≃Fin k) (w : (Fin m→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m→c.scope→D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions))
    (connectedStep : ∀ bound,SmallerNonlinearIH w bound → SmallerStrategyCriticalityIH w bound →
      EarlierConnectedCoverIH w bound) : StateSpec P w (step (R := R) domain w solve raw) := by
  let pre := ScopedReductionIterationMachine.run (R := R) domain w solve raw
  obtain ⟨hpre,hhalt⟩ := ScopedReductionIterationMachine.run_spec domain w hw.1.1 P hcard
    raw hraw hclosed htables solve hIH
  obtain ⟨A,hrep,hsub,hsol,hAclosed,hreject,hchange,hterminal⟩ := hpre
  have hSAT : (P.withDomains A).Solutions.Nonempty ↔ P.Solutions.Nonempty := by rw [hsol]
  change StateSpec P w (if pre.1 then pre else nonlinear w pre.2.2)
  by_cases hp : pre.1=true
  · simp only [hp,if_true]
    refine ⟨⟨A,hAclosed⟩,hrep,hsub,hSAT,hreject,?_,?_⟩
    · intro hf
      exact Bool.noConfusion (hp.symm.trans hf)
    · intro hf
      exact Bool.noConfusion (hp.symm.trans hf)
  · have hpf : pre.1=false := Bool.eq_false_iff.mpr hp
    have hstopped : pre.2.1=false := hhalt.resolve_left hp
    obtain ⟨hone,hcycle,hirr,hne,hfeasible⟩ := hterminal hpf hstopped
    let Q := P.withDomains A
    let report := NonlinearDomainStepMachine.run w pre.2.2
    rw [if_neg hp]
    by_cases hn : report.1.1=true
    · have h97 : SmallerNonlinearIH w (CSP.DomainProfile.domainRank Q.vars Q.domains+1) :=
        (sourceNine_joint_bounds_of_connected_cover_steps hw hr connectedStep
        (CSP.DomainProfile.domainRank Q.vars Q.domains)).1
      obtain ⟨B,hBrep,hBsub,hBclosed,hBmass,hBSAT⟩ := NonlinearDomainStepMachine.run_satisfiability_step
        w hw hr Q pre.2.2 hrep hAclosed htables hcycle hirr h97 hn
      refine ⟨⟨B,hBclosed⟩,hBrep,fun x => (hBsub x).trans (hsub x),hBSAT.trans hSAT,?_,?_,?_⟩
      · intro hbad
        cases hbad
      · intro _ _
        exact hBmass.trans_le (Finset.sum_le_sum (fun x _ => Finset.card_le_card (hsub x)))
      · intro _ hbad
        exact Bool.noConfusion (hn.symm.trans hbad)
    · have hnf : report.1.1=false := Bool.eq_false_iff.mpr hn
      have hsame := NonlinearDomainStepMachine.run_failed w pre.2.2 hnf
      have hlinear := NonlinearDomainStepMachine.run_linear_terminal w hw hr Q pre.2.2 hrep hAclosed hnf
      refine ⟨⟨A,hAclosed⟩,?_,hsub,hSAT,?_,?_,?_⟩
      · simpa only [nonlinear,hsame] using hrep
      · intro hbad
        cases hbad
      · intro _ hbad
        exact Bool.noConfusion (hnf.symm.trans hbad)
      · intro _ _
        exact ⟨hone,hcycle,hirr,hne,hfeasible,hlinear.1,hlinear.2⟩

abbrev Halted := ScopedReductionIterationMachine.Halted (D := D)

theorem fold_halted (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D))
    (h : Halted state) : FoldMachine.fold (advance (R := R) domain w solve) xs state=state := by
  have hstop (a : Unit) : advance (R := R) domain w solve (a,state)=state := by
    rcases h with hr|hc
    · simp only [advance,hr,Bool.true_or,if_true]
    · simp only [advance,hc,Bool.not_false,Bool.or_true,if_true]
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,hstop,ih]

theorem rounds_spec (domain : D≃Fin k) (w : (Fin m→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ m)
    (fuel : List Unit) (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m→c.scope→D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions))
    (connectedStep : ∀ bound,SmallerNonlinearIH w bound → SmallerStrategyCriticalityIH w bound →
      EarlierConnectedCoverIH w bound)
    (hmass : CSP.domainMass P.domains<fuel.length) :
    StateSpec P w (FoldMachine.fold (advance (R := R) domain w solve) fuel (false,(true,raw))) ∧
      Halted (FoldMachine.fold (advance (R := R) domain w solve) fuel (false,(true,raw))) := by
  induction fuel generalizing P raw with
  | nil => simp only [List.length_nil] at hmass; omega
  | cons a fuel ih =>
    simp only [FoldMachine.fold_cons,advance,Bool.false_or,Bool.not_true,Bool.false_eq_true,if_false]
    let out := step (R := R) domain w solve raw
    change StateSpec P w (FoldMachine.fold (advance (R := R) domain w solve) fuel out) ∧
      Halted (FoldMachine.fold (advance (R := R) domain w solve) fuel out)
    have hstep : StateSpec P w out := step_spec domain w hw hr P hcard raw hraw hclosed htables solve hIH connectedStep
    by_cases hhalt : Halted out
    · rw [fold_halted domain w solve fuel out hhalt]
      exact ⟨hstep,hhalt⟩
    · have hr0 : out.1=false := Bool.eq_false_iff.mpr (fun h => hhalt (Or.inl h))
      have hc : out.2.1=true := Bool.eq_true_of_not_eq_false (fun h => hhalt (Or.inr h))
      obtain ⟨B,hrep,hsub,hSAT,_,hchange,_⟩ := hstep
      have hdecrease := hchange hr0 hc
      have hmassB : CSP.domainMass B.domains<fuel.length := by simp only [List.length_cons] at hmass; omega
      have hmax := ScopedReductionStepMachine.maxDomainSize_withDomains_le P B.domains hsub
      have hnext := ih (P.withDomains B.domains) (hcard.withDomains B.domains) out.2.2 hrep B.closed htables
        (fun Q rawQ hs hb hd ht he => hIH Q rawQ (hs.trans_le hmax) hb hd ht he) hmassB
      have hout : out=(false,(true,out.2.2)) := Prod.ext hr0 (Prod.ext hc rfl)
      rw [hout]
      exact ⟨StateSpec.lift P B.domains hsub hSAT w _ hnext.1,hnext.2⟩

theorem run_spec (domain : D≃Fin k) (w : (Fin m→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : ∀Q : CSP.ScopedInstance (Fin n) D,∀rawQ : ScopedInstanceMachine.Data (D := D),
      Q.maxDomainSize<P.maxDomainSize → Q.BoundedArity R → (∀x,IsSubuniverse w (Q.domains x : Set D)) →
      (∀c∈Q.constraints,∀a : Fin m→c.scope→D,
        (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table) →
      ScopedInstanceMachine.Represents Q rawQ → (solve rawQ=true ↔ ∃φ,φ∈Q.Solutions))
    (connectedStep : ∀ bound,SmallerNonlinearIH w bound → SmallerStrategyCriticalityIH w bound →
      EarlierConnectedCoverIH w bound) :
    StateSpec P w (run (R := R) domain w solve raw) ∧ Halted (run (R := R) domain w solve raw) := by
  apply rounds_spec domain w hw hr (ScopedReductionIterationMachine.setup raw).1 P hcard raw hraw
    hclosed htables solve hIH connectedStep
  simp only [ScopedReductionIterationMachine.setup,List.length_append,List.length_singleton,hraw.2.1,
    DomainTableMachine.massMarkers_ofFn]
  omega

end ImpDichotomy.Complexity.NonlinearPreprocessingMachine
