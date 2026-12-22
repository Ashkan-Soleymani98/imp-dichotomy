import ImpDichotomy.CSP.CollapsedAuxiliaryBodies
import ImpDichotomy.CSP.CopiedMinimalSubdirect

/-!
# Minimal strategy restriction of the actual auxiliary system is subdirect

The original component provides actual ambient solutions with every
coordinate value and at least one actual reduced solution.  Its collapsed
copies give these two facts for Υ.  The four-type minimal restriction
theorem then supplies every reduced coordinate witness.  In particular,
this proof does not assert a lift of a fixed after-cover tuple.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D}
  {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q, DecidableEq (P.constraint q).Index]
  (F : ForkData P (fun x => A.operation x))

theorem auxiliaryBody_minimal_subdirect
    {P₀ : ScopedInstance X D} {kind : ReductionKind}
    (hmin : IsMinimalReductionOfType P₀ kind A B)
    (root : Fin m) (hk : 2 ≤ k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (hparent : ∀ z, gadgetParent F root (by omega) hcycle r i z ∈ P₀.vars)
    (hv : IsSpecialWeakNearUnanimity v)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hne : ((F.componentSystem root).restrictedSolutions (A.relative B)).Nonempty) :
    IsSubdirectRelation ((auxiliaryBody F root (by omega) hcycle r i).restrictDomains
      (fun z => A.relative B (gadgetParent F root (by omega) hcycle r i z))).Solutions := by
  classical
  letI : Fintype (GadgetVariable F root) := Fintype.ofFinite _
  exact IsMinimalReductionOfType.copied_native_subdirect hmin
    (gadgetParent F root (by omega) hcycle r i) hparent
    (auxiliaryBody_compatible F root (by omega) hcycle r i) hv hk
    (auxiliaryBody_subdirect F root (by omega) hcycle r i hsub)
    (auxiliaryBody_restricted_nonempty F root (by omega) hcycle r i (A.relative B) hne)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
