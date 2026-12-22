import ImpDichotomy.CSP.AuxiliaryKeyCoverFamilies
import ImpDichotomy.CSP.NativeCopiedCoverDomains

/-!
# Derived reduced subdirectness and preservation for every actual Υ cover

The key-family presentations are concrete copied systems. Their domain
systems inherit original witnesses through their parent maps. The actual
minimal strategy step and original component witnesses therefore give
subdirectness for every selected cover, rather than requiring it as a
separate key-relation hypothesis.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D}
  {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q, DecidableEq (P.constraint q).Index]
  (F : ForkData P (fun x => A.operation x))

theorem auxiliaryBody_cover_minimal_subdirect
    {P₀ : ScopedInstance X D} {kind : ReductionKind}
    (hmin : IsMinimalReductionOfType P₀ kind A B)
    (root : Fin m) (hk : 2 ≤ k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (hparent : ∀ z, gadgetParent F root (by omega) hcycle r i z ∈ P₀.vars)
    (hv : IsSpecialWeakNearUnanimity v)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hne : ((F.componentSystem root).restrictedSolutions (A.relative B)).Nonempty)
    (C : Presentation (auxiliaryBody F root (by omega) hcycle r i).namedInstance
      (fun z : auxiliaryFreeNames F root => z.val)) :
    IsSubdirectRelation (C.domainSystem
      (fun z => B.domains (gadgetParent F root (by omega) hcycle r i z))).Solutions := by
  exact System.named_cover_restriction_subdirect _ _
    (fun z => hmin.1.1 (gadgetParent F root (by omega) hcycle r i z)) C
    (auxiliaryBody_minimal_subdirect F hmin root hk hcycle r i hparent hv hsub hne)

theorem auxiliaryBody_cover_preserved (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : Presentation (auxiliaryBody F root hk hcycle r i).namedInstance
      (fun z : auxiliaryFreeNames F root => z.val)) :
    (C.domainSystem (fun z => B.domains (gadgetParent F root hk hcycle r i z))).PreservedBy
      (fun y => B.operation (gadgetParent F root hk hcycle r i (C.parent y))) := by
  exact C.domainSystem_preserved _
    ((auxiliaryBody F root hk hcycle r i).namedLanguage_preserves
      (fun z => A.closed (gadgetParent F root hk hcycle r i z))
      (auxiliaryBody_compatible F root hk hcycle r i))
    (fun z => B.closed (gadgetParent F root hk hcycle r i z))

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
