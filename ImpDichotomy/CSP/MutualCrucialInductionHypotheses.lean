import ImpDichotomy.CSP.NonlinearInductionHypotheses
import ImpDichotomy.CSP.LinkedConnectedSelections
import ImpDichotomy.CSP.SimultaneousCrucialCovers
import ImpDichotomy.CSP.NativeScopedSystems

/-! # Exact earlier/smaller hypotheses of the source Section 9 induction

These definitions state the required one-step native corollary of 9.8 at
a strictly smaller FINAL profile, and the earlier 9.6 result at an at-most
current INITIAL profile. They are explicit unresolved induction
hypotheses, not axioms or proved existence principles. The 9.6 output
contains an actual normalized expanded cover, actual pulled-back
cruciality, and literal linked connected selection data with its failure
of subdirectness. Criticality concerns the actual typed domain carriers.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

def SmallerOneStepCriticalityIH (w : (Fin r → D) → D) (bound : ℕ) : Prop :=
  ∀ {n m : ℕ} (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j,DecidableEq (P.constraint j).Index],
    (∀ j,Function.Injective (P.constraint j).scope) →
    P.PreservedBy (fun x => B.operation x) →
    ∀ kind,IsMinimalReductionOfType P.toScoped kind B T → IsProperReduction P.toScoped B T →
    DomainProfile.domainRank P.toScoped.vars T.domains < bound →
    (∀ x,(T.domains x).Nonempty) → P.IsOneConsistentOn (fun x => B.relative T x) →
    P.IsPathCycleConsistent → P.toScoped.IsIrreducible →
    P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x) →
    ForkData P (fun x => B.operation x)

def EarlierConnectedCoverIH (w : (Fin r → D) → D) (bound : ℕ) : Prop :=
  ∀ {n m : ℕ} (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j,DecidableEq (P.constraint j).Index],
    (∀ j,Function.Injective (P.constraint j).scope) →
    P.PreservedBy (fun x => B.operation x) →
    ∀ kind,IsMinimalReductionOfType P.toScoped kind B T → IsProperReduction P.toScoped B T →
    DomainProfile.domainRank P.toScoped.vars B.domains ≤ bound →
    (∀ x,(T.domains x).Nonempty) → P.IsOneConsistentOn (fun x => B.relative T x) →
    P.IsPathCycleConsistent → P.toScoped.IsIrreducible →
    P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x) →
    ∀ F : ForkData P (fun x => B.operation x),¬F.IsConnected →
    ∃ C : NormalizedExpandedCover P (fun x => B.operation x),
      C.system.IsCrucial (fun y => B.operation (C.parent y))
        (fun y => B.relative T (C.parent y)) ∧
      Nonempty (NonSubdirectLinkedConnectedSelection C.system (fun y => B.operation (C.parent y)))

end ImpDichotomy.CSP.ScopedInstance
