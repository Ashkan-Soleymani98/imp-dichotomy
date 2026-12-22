import ImpDichotomy.Complexity.MachineScopedSolverUnrolling
import ImpDichotomy.Complexity.MachineLinearFibreCalls

/-! # The compiled lower program supplies the existing actual recursive-call interfaces -/

namespace ImpDichotomy.Complexity.ScopedSolverRecursion

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {n N K m R : ℕ}
    {w : (Fin m→D)→D}

theorem Earlier.maxDomainSize_le {P : CSP.ScopedInstance (Fin n) D}
    {Q : CSP.ScopedInstance (Fin N) D} (h : Earlier R P Q) :
    Q.maxDomainSize≤P.maxDomainSize := h.elim Nat.le_of_lt And.left

theorem Earlier.trans {P : CSP.ScopedInstance (Fin n) D}
    {Q : CSP.ScopedInstance (Fin N) D} {T : CSP.ScopedInstance (Fin K) D}
    (hPQ : Earlier R P Q) (hQT : Earlier R Q T) : Earlier R P T := by
  rcases hPQ with hPQ | ⟨hPQ,hrelPQ⟩
  · exact .inl ((Earlier.maxDomainSize_le hQT).trans_lt hPQ)
  · rcases hQT with hQT | ⟨hQT,hrelQT⟩
    · exact .inl (hQT.trans_le hPQ)
    · exact .inr ⟨hQT.trans hPQ,hrelQT.trans hrelPQ⟩

theorem earlier_of_nondecreasing_caller {P : CSP.ScopedInstance (Fin n) D}
    {Q : CSP.ScopedInstance (Fin N) D} {T : CSP.ScopedInstance (Fin K) D}
    (hmax : Q.maxDomainSize≤P.maxDomainSize)
    (hrelations : FiniteLanguageRanks.languageRank R Q.domains Q.constraints≤
      FiniteLanguageRanks.languageRank R P.domains P.constraints)
    (hquery : Earlier R Q T) : Earlier R P T := by
  rcases hquery with hquery | ⟨hqmax,hqrel⟩
  · exact .inl (hquery.trans_le hmax)
  · exact .inr ⟨hqmax.trans hmax,hqrel.trans_le hrelations⟩

theorem EarlierCorrect.strictMax {P : CSP.ScopedInstance (Fin n) D}
    {child : ScopedInstanceMachine.Data (D := D) → Bool} (h : EarlierCorrect w R P child) :
    LinearFibreCallMachine.SmallerCorrect P w R child := by
  intro Q raw hmax hR hclosed htables hraw
  exact h n Q raw ⟨hR,hclosed,htables⟩ hraw (.inl hmax)

theorem EarlierCorrect.weaker {P : CSP.ScopedInstance (Fin n) D}
    {child : ScopedInstanceMachine.Data (D := D) → Bool} (h : EarlierCorrect w R P child)
    (Q : CSP.ScopedInstance (Fin N) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hgood : Good w R Q) (hraw : ScopedInstanceMachine.Represents Q raw)
    (hmax : Q.maxDomainSize≤P.maxDomainSize)
    (hrelations : FiniteLanguageRanks.languageRank R Q.domains Q.constraints<
      FiniteLanguageRanks.languageRank R P.domains P.constraints) :
    child raw=true ↔ Q.Solutions.Nonempty :=
  h N Q raw hgood hraw (.inr ⟨hmax,hrelations⟩)

theorem EarlierCorrect.at_earlier_caller {P : CSP.ScopedInstance (Fin n) D}
    {Q : CSP.ScopedInstance (Fin N) D} {child : ScopedInstanceMachine.Data (D := D) → Bool}
    (h : EarlierCorrect w R P child) (hPQ : Earlier R P Q) : EarlierCorrect w R Q child := by
  intro K T raw hgood hraw hearlier
  exact h K T raw hgood hraw (hPQ.trans hearlier)

theorem EarlierCorrect.at_restricted_caller {P : CSP.ScopedInstance (Fin n) D}
    {Q : CSP.ScopedInstance (Fin N) D} {child : ScopedInstanceMachine.Data (D := D) → Bool}
    (h : EarlierCorrect w R P child) (hmax : Q.maxDomainSize≤P.maxDomainSize)
    (hrelations : FiniteLanguageRanks.languageRank R Q.domains Q.constraints≤
      FiniteLanguageRanks.languageRank R P.domains P.constraints) : EarlierCorrect w R Q child := by
  intro K T raw hgood hraw hearlier
  exact h K T raw hgood hraw (earlier_of_nondecreasing_caller hmax hrelations hearlier)

theorem solverAt_earlierCorrect (layer : Layer D) (hstep : LayerCorrect w R layer)
    (levels : ℕ) (P : CSP.ScopedInstance (Fin n) D) (hlevels : measure R P≤levels) :
    EarlierCorrect w R P (solverAt layer levels) := by
  intro N Q raw hgood hraw hearlier
  exact solverAt_correct w layer hstep levels N Q raw hgood hraw
    ((measure_lt_of_earlier P Q hgood.1 hearlier).trans_le hlevels)

end ImpDichotomy.Complexity.ScopedSolverRecursion
