import ImpDichotomy.Complexity.NonlinearWeakerStepCorrectness

/-!
# Finite-mass convergence to nonlinear terminal and actual all-weaker SD

Every repeating outer round strictly reduces the original ambient domain
mass. Nonlinear changes preserve SAT, while support changes preserve all
current solutions. Earlier-callback validity is retained by actual domain
restriction and current filtered-language rank monotonicity. No connected
cover construction, unbounded solver, or extra solution-preservation premise
is used.
-/

namespace ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine

open Algebra Algorithm CSP.ScopedInstance ScopedSolverRecursion

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

theorem fold_halted (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D))
    (h : Halted state) : FoldMachine.fold (advance (R := R) domain w child) xs state=state := by
  have hstop (a : Unit) : advance (R := R) domain w child (a,state)=state := by
    rcases h with hr | hc
    · simp only [advance,hr,Bool.true_or,if_true]
    · simp only [advance,hc,Bool.not_false,Bool.or_true,if_true]
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,hstop,ih]

theorem rounds_spec (domain : D≃Fin k) (w : (Fin m→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m) (fuel : List Unit)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀rows : Fin m→c.scope→D,
      (∀i,rows i∈c.table) → (fun x => w (fun i => rows i x))∈c.table)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (hchild : EarlierCorrect w R P child)
    (hmass : CSP.domainMass P.domains<fuel.length) :
    StateSpec P w (FoldMachine.fold (advance (R := R) domain w child) fuel (false,(true,raw))) ∧
      Halted (FoldMachine.fold (advance (R := R) domain w child) fuel (false,(true,raw))) := by
  induction fuel generalizing P raw with
  | nil => simp only [List.length_nil] at hmass; omega
  | cons a fuel ih =>
      simp only [FoldMachine.fold_cons,advance,Bool.false_or,Bool.not_true,Bool.false_eq_true,if_false]
      let out := step (R := R) domain w child raw
      change StateSpec P w (FoldMachine.fold (advance (R := R) domain w child) fuel out) ∧
        Halted (FoldMachine.fold (advance (R := R) domain w child) fuel out)
      have hstep : StateSpec P w out := step_spec domain w hw hr P hcard raw hraw hclosed htables child hchild
      by_cases hhalt : Halted out
      · rw [fold_halted domain w child fuel out hhalt]
        exact ⟨hstep,hhalt⟩
      · have hr0 : out.1=false := Bool.eq_false_iff.mpr (fun h => hhalt (Or.inl h))
        have hc : out.2.1=true := Bool.eq_true_of_not_eq_false (fun h => hhalt (Or.inr h))
        obtain ⟨B,hrep,hsub,hSAT,_,hchange,_⟩ := hstep
        have hdecrease := hchange hr0 hc
        have hmassB : CSP.domainMass B.domains<fuel.length := by
          simp only [List.length_cons] at hmass
          omega
        have hnext := ih (P.withDomains B.domains) (hcard.withDomains B.domains) out.2.2 hrep
          B.closed htables (earlierCorrect_withDomains P B.domains hsub child hchild) hmassB
        have hout : out=(false,(true,out.2.2)) := Prod.ext hr0 (Prod.ext hc rfl)
        rw [hout]
        exact ⟨StateSpec.lift P B.domains hsub hSAT _ hnext.1,hnext.2⟩

theorem run_spec (domain : D≃Fin k) (w : (Fin m→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀rows : Fin m→c.scope→D,
      (∀i,rows i∈c.table) → (fun x => w (fun i => rows i x))∈c.table)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (hchild : EarlierCorrect w R P child) :
    StateSpec P w (run (R := R) domain w child raw) ∧ Halted (run (R := R) domain w child raw) := by
  apply rounds_spec domain w hw hr (ScopedReductionIterationMachine.setup raw).1
    P hcard raw hraw hclosed htables child hchild
  simp only [ScopedReductionIterationMachine.setup,List.length_append,List.length_singleton,hraw.2.1,
    DomainTableMachine.massMarkers_ofFn]
  omega

theorem preprocess_correct (domain : D≃Fin k) (w : (Fin m→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,∀rows : Fin m→c.scope→D,
      (∀i,rows i∈c.table) → (fun x => w (fun i => rows i x))∈c.table)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (hchild : EarlierCorrect w R P child) :
    ∃ B : ClosedDomains (X := Fin n) w,
      ScopedInstanceMachine.Represents (P.withDomains B.domains) (run (R := R) domain w child raw).2.2 ∧
      (∀x,B.domains x⊆P.domains x) ∧
      ((P.withDomains B.domains).Solutions.Nonempty ↔ P.Solutions.Nonempty) ∧
      (if (run (R := R) domain w child raw).1 then ¬P.Solutions.Nonempty else Terminal P B) := by
  obtain ⟨hspec,hhalt⟩ := run_spec domain w hw hr P hcard raw hraw hclosed htables child hchild
  obtain ⟨B,hrep,hsub,hSAT,hreject,_,hterminal⟩ := hspec
  refine ⟨B,hrep,hsub,hSAT,?_⟩
  by_cases hrej : (run (R := R) domain w child raw).1=true
  · rw [if_pos hrej]
    exact hreject hrej
  · rw [if_neg hrej]
    exact hterminal (Bool.eq_false_iff.mpr hrej) (hhalt.resolve_left hrej)

theorem terminal_empty_satisfiable (P : CSP.ScopedInstance (Fin n) D)
    (w : (Fin m→D)→D) (output : State (D := D))
    (hspec : StateSpec P w output) (hhalt : Halted output) (haccept : output.1=false)
    (hconstraints : P.constraints=[]) : P.Solutions.Nonempty := by
  obtain ⟨B,_,_,hSAT,_,_,hterminal⟩ := hspec
  have hstop : output.2.1=false := hhalt.resolve_left (by rw [haccept]; decide)
  have hterm := hterminal haccept hstop
  apply hSAT.mp
  apply solutions_nonempty_of_empty_constraints (P.withDomains B.domains) hconstraints
  exact hterm.1.2.2.2.1

end ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine
