import ImpDichotomy.Complexity.MachineNonlinearWeakerPreprocessing
import ImpDichotomy.Complexity.UnconditionalNonlinearPreprocessing
import ImpDichotomy.Complexity.CheckWeakerInstanceCorrectness
import ImpDichotomy.Complexity.ScopedSolverCallbackAdapters
import ImpDichotomy.Complexity.LanguageRestrictionRanks

/-! # Exact invariants of the actual combined preprocessing state -/

namespace ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine

open Algebra Algorithm CSP.ScopedInstance ScopedSolverRecursion

variable {D : Type} [Fintype D] [DecidableEq D] {R n m : ℕ} {w : (Fin m→D)→D}

def AllWeakerSubdirect (P : CSP.ScopedInstance (Fin n) D)
    (B : ClosedDomains (X := Fin n) w) : Prop :=
  CSP.Relations.IsSubdirectRelation
    ((P.domainSystem B).solutionsAfterAllWeakenings (P.domainOperations B))

def Terminal (P : CSP.ScopedInstance (Fin n) D) (B : ClosedDomains (X := Fin n) w) : Prop :=
  NonlinearPreprocessingMachine.Terminal P B ∧ AllWeakerSubdirect P B

def StateSpec (P : CSP.ScopedInstance (Fin n) D) (w : (Fin m→D)→D) (output : State (D := D)) : Prop :=
  ∃ B : ClosedDomains (X := Fin n) w,
    ScopedInstanceMachine.Represents (P.withDomains B.domains) output.2.2 ∧
    (∀ x,B.domains x⊆P.domains x) ∧
    ((P.withDomains B.domains).Solutions.Nonempty ↔ P.Solutions.Nonempty) ∧
    (output.1=true → ¬P.Solutions.Nonempty) ∧
    (output.1=false → output.2.1=true → CSP.domainMass B.domains<CSP.domainMass P.domains) ∧
    (output.1=false → output.2.1=false → Terminal P B)

abbrev Halted := ScopedReductionIterationMachine.Halted (D := D)

theorem StateSpec.lift (P : CSP.ScopedInstance (Fin n) D) (domains : CSP.Domains (Fin n) D)
    (hsub : ∀ x,domains x⊆P.domains x)
    (hSAT : (P.withDomains domains).Solutions.Nonempty ↔ P.Solutions.Nonempty)
    (output : State (D := D)) (h : StateSpec (P.withDomains domains) w output) : StateSpec P w output := by
  obtain ⟨B,hrep,hBsub,hsol,hreject,hchange,hterminal⟩ := h
  refine ⟨B,hrep,fun x => (hBsub x).trans (hsub x),hsol.trans hSAT,?_,?_,hterminal⟩
  · intro hr hs
    exact hreject hr (hSAT.mpr hs)
  · intro hr hc
    have hm : CSP.domainMass domains≤CSP.domainMass P.domains :=
      Finset.sum_le_sum (fun x _ => Finset.card_le_card (hsub x))
    exact (hchange hr hc).trans_le hm

theorem earlierCorrect_withDomains (P : CSP.ScopedInstance (Fin n) D)
    (domains : CSP.Domains (Fin n) D) (hsub : ∀ x,domains x⊆P.domains x)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (hchild : EarlierCorrect w R P child) :
    EarlierCorrect w R (P.withDomains domains) child :=
  hchild.at_restricted_caller
    (ScopedReductionStepMachine.maxDomainSize_withDomains_le P domains hsub)
    (FiniteLanguageRanks.languageRank_mono R P.domains domains hsub P.constraints)

theorem emptyConstraints_iff (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    emptyConstraints raw=true ↔ P.constraints=[] := by
  simp only [emptyConstraints,decide_eq_true_eq]
  rw [←hraw.2.2.length_eq,List.length_eq_zero_iff]

theorem allWeakerSubdirect_of_empty_constraints (P : CSP.ScopedInstance (Fin n) D)
    (B : ClosedDomains (X := Fin n) w) (hconstraints : P.constraints=[])
    (hne : ∀ x : P.vars,(B.domains x.val).Nonempty) : AllWeakerSubdirect P B := by
  classical
  let base : ∀ x : P.vars,(B.domains x.val : Set D) :=
    fun x => ⟨Classical.choose (hne x),Classical.choose_spec (hne x)⟩
  intro x a
  refine ⟨Function.update base x a,?_,Function.update_self _ _ _⟩
  intro j
  have hj := j.isLt
  have hlen : P.constraints.length=0 := congrArg List.length hconstraints
  omega

theorem solutions_nonempty_of_empty_constraints (P : CSP.ScopedInstance (Fin n) D)
    (hconstraints : P.constraints=[]) (hne : P.NonemptyDomains) : P.Solutions.Nonempty := by
  classical
  let assignment : P.vars→D := fun x => Classical.choose (hne x.val x.property)
  refine ⟨assignment,fun x => Classical.choose_spec (hne x.val x.property),?_⟩
  intro c hc
  rw [hconstraints] at hc
  cases hc

end ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine
