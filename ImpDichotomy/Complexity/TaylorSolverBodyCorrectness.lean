import ImpDichotomy.Complexity.MachineTaylorSolverBody

/-!
# Correctness composition of the concrete Taylor solver body

The remaining terminal-stage obligation concerns the literal unified
image-learning program on a represented, compatible, terminal instance.
All small-domain cases, preprocessing rejection, domain restriction, and
legal recursive-call transfers are proved here. This conditional interface
is not an unconditional Taylor-CSP tractability theorem.
-/

namespace ImpDichotomy.Complexity.TaylorSolverBodyMachine

open Algebra Algorithm CSP.ScopedInstance ScopedSolverRecursion

variable {D : Type} [Fintype D] [DecidableEq D] {k m R n : ℕ}

/-- The precise remaining semantic obligation of the actual terminal stage.
Its callback is an actual program, correct only on represented strictly
smaller compatible inputs. Its execution certificate is supplied separately
by the concrete layer compiler. -/
def TerminalCorrect (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ) : Prop :=
  ∀ (child : ScopedInstanceMachine.Data (D := D)→Bool) (n : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hgood : Good w R P),
    ScopedInstanceMachine.Represents P raw →
    NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hgood.2.1⟩ →
    1 < P.maxDomainSize → LinearFibreCallMachine.SmallerCorrect P w R child →
    (ImageLearningTerminalMachine.decision w hm R child raw=true ↔ P.Solutions.Nonempty)

theorem afterPreprocessing_correct_of_terminal
    (w : (Fin m→D)→D) (hm : 2 ≤ m) (hterminal : TerminalCorrect w hm R)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hgood : Good w R P) (hraw : ScopedInstanceMachine.Represents P raw)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hgood.2.1⟩)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : LinearFibreCallMachine.SmallerCorrect P w R child) :
    afterPreprocessing (R := R) w hm child raw=true ↔ P.Solutions.Nonempty := by
  apply ScopedSmallDomainsMachine.withBase_correct P raw hraw
  intro hlarge
  exact hterminal child n P raw hgood hraw hterm hlarge hchild

/-- The literal first branch is unconditional, including empty carriers,
false nullaries and unused declared variables with empty domains. -/
theorem body_correct_of_small
    (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (hsmall : P.maxDomainSize ≤ 1)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) :
    body (R := R) domain w hm child raw=true ↔ P.Solutions.Nonempty := by
  have hcheck := (ScopedSmallDomainsMachine.check_represents P raw hraw).mpr hsmall
  simpa only [body,ScopedSmallDomainsMachine.withBase,hcheck,if_true] using
    ScopedBaseCaseMachine.check_of_represents P raw hraw hsmall

/-- Every branch of the actual preprocessing wrapper is correct, assuming
only the terminal-stage property above. The strict-domain callback is
transferred at the same restricted caller that the output represents. -/
theorem large_correct_of_terminal
    (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (hterminal : TerminalCorrect w hm R)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hgood : Good w R P) (hraw : ScopedInstanceMachine.Represents P raw)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (hchild : EarlierCorrect w R P child) :
    large (R := R) domain w hm child raw=true ↔ P.Solutions.Nonempty := by
  let output := NonlinearWeakerPreprocessingMachine.run (R := R) domain w child raw
  obtain ⟨hspec,hhalt⟩ := NonlinearWeakerPreprocessingMachine.run_spec domain w hw hr P hgood.1
    raw hraw hgood.2.1 hgood.2.2 child hchild
  change NonlinearWeakerPreprocessingMachine.StateSpec P w output at hspec
  change NonlinearWeakerPreprocessingMachine.Halted output at hhalt
  obtain ⟨B,hrep,hsub,hSAT,hreject,hchange,hterm⟩ := hspec
  change (if output.1 then false else afterPreprocessing (R := R) w hm child output.2.2)=true ↔ _
  by_cases hrej : output.1=true
  · simp only [hrej,if_true,Bool.false_eq_true]
    exact ⟨False.elim,fun hs=>hreject hrej hs⟩
  · have hr0 : output.1=false := Bool.eq_false_iff.mpr hrej
    have hstop : output.2.1=false := hhalt.resolve_left hrej
    have hgoodB : Good w R (P.withDomains B.domains) :=
      ⟨hgood.1.withDomains B.domains,B.closed,hgood.2.2⟩
    have htermB : NonlinearWeakerPreprocessingMachine.Terminal (P.withDomains B.domains)
        ⟨(P.withDomains B.domains).domains,hgoodB.2.1⟩ := hterm hr0 hstop
    have hcaller : EarlierCorrect w R (P.withDomains B.domains) child :=
      NonlinearWeakerPreprocessingMachine.earlierCorrect_withDomains P B.domains hsub child hchild
    have hafter := afterPreprocessing_correct_of_terminal w hm hterminal (P.withDomains B.domains)
      output.2.2 hgoodB hrep htermB child hcaller.strictMax
    simpa only [hr0,Bool.false_eq_true,if_false] using hafter.trans hSAT

theorem body_correct_of_terminal
    (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (hterminal : TerminalCorrect w hm R)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hgood : Good w R P) (hraw : ScopedInstanceMachine.Represents P raw)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (hchild : EarlierCorrect w R P child) :
    body (R := R) domain w hm child raw=true ↔ P.Solutions.Nonempty := by
  apply ScopedSmallDomainsMachine.withBase_correct P raw hraw
  intro _
  exact large_correct_of_terminal domain w hm hw hr hterminal P raw hgood hraw child hchild

theorem layerCorrect_of_terminal
    (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (hterminal : TerminalCorrect w hm R) :
    LayerCorrect w R (layer (R := R) domain w hm) := by
  intro child n P raw hgood hraw hchild
  exact body_correct_of_terminal domain w hm hw hr hterminal P raw hgood hraw child hchild

theorem solve_correct_of_terminal
    (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (hterminal : TerminalCorrect w hm R)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hgood : Good w R P) (hraw : ScopedInstanceMachine.Represents P raw) :
    solve (R := R) domain w hm raw=true ↔ P.Solutions.Nonempty :=
  ScopedSolverRecursion.solve_correct w (layer (R := R) domain w hm)
    (layerCorrect_of_terminal domain w hm hw hr hterminal) P raw hgood hraw

/-- The finite unrolling uses the already checked all-data TM2 compiler.
Only its local terminal correctness remains a hypothesis. -/
noncomputable def certifiedSolverOfTerminal
    (domain : D≃Fin k) (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (hterminal : TerminalCorrect w hm R) : CertifiedSolver w R :=
  compileSolver w (layer (R := R) domain w hm)
    (layerCorrect_of_terminal domain w hm hw hr hterminal)

end ImpDichotomy.Complexity.TaylorSolverBodyMachine
