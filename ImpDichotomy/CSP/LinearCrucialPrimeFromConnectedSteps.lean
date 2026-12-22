import ImpDichotomy.CSP.LinearCrucialPrimeInductionStep
import ImpDichotomy.CSP.SourceNineWellFoundedAssembly
import ImpDichotomy.CSP.CrucialLinearOneConsistency
import ImpDichotomy.CSP.ExpandedCoverPrimeExtensions
import ImpDichotomy.CSP.NativeOneStepCriticalityCorollary
import ImpDichotomy.CSP.NativeCoverIrreducibility

/-! # The guarded source 9.15 construction from the joint induction

Its only remaining theorem-construction premise is the actual connected
cover step. All criticality bounds and both prime-extension cases are
proved by the checked joint induction and literal source constructions.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations AlgebraicReductions ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n m r : ℕ}
    {w : (Fin r→D)→D} {A B : ClosedDomains (X := Fin n) w}
    {P : System (Fin n) (fun x => (A.domains x : Set D)) m}
    [∀ j,DecidableEq (P.constraint j).Index]

theorem exists_prime_extension_of_linear_crucial_connected_steps
    (hmin : IsMinimalReductionOfType P.toScoped .linear A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hBne : ∀ x,(B.domains x).Nonempty)
    (hP : P.PreservedBy (fun x => A.operation x))
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3≤r)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible) (hlinked : P.IsLinked)
    (hcr : P.IsCrucial (fun x => A.operation x) (fun x => A.relative B x))
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings (fun x => A.operation x)))
    (connectedStep : ∀ bound,SmallerNonlinearIH w bound → SmallerStrategyCriticalityIH w bound →
      EarlierConnectedCoverIH w bound) :
    ∃ selected : Fin m,∃ p : ℕ,p.Prime ∧
      IsIdempotent (sumOperation (G := ZMod p) (k := r)) ∧
      ∃ ζ : Set ((∀ i,(A.domains ((P.constraint selected).scope i) : Set D))×ZMod p),
        CompatibleRelation (Relations.productOperation (fun i => A.operation ((P.constraint selected).scope i)))
          (sumOperation (G := ZMod p) (k := r)) ζ ∧
        (P.constraint selected).relation⊂Prod.fst '' ζ ∧
        ∀ a,(a,0)∈ζ ↔ a∈(P.constraint selected).relation := by
  let bound := DomainProfile.domainRank P.toScoped.vars A.domains
  have allBounds : ∀ b,SmallerNonlinearIH w (b+1) ∧ SmallerStrategyCriticalityIH w (b+1) :=
    sourceNine_joint_bounds_of_connected_cover_steps hw (by omega) connectedStep
  have h96 : EarlierConnectedCoverIH w bound := connectedStep bound
    (SmallerNonlinearIH.mono (allBounds bound).1 (Nat.le_succ bound))
    (SmallerStrategyCriticalityIH.mono (allBounds bound).2 (Nat.le_succ bound))
  exact exists_prime_extension_of_linear_crucial_induction hmin hproper hBne hP hinj hw hr
    hcycle hirr hlinked hcr hsub (allBounds bound).2 h96

end ImpDichotomy.CSP.Heterogeneous
