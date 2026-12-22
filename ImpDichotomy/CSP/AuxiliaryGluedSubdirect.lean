import ImpDichotomy.CSP.AuxiliaryGluedAlgebras

/-!
# Reduced coordinate witnesses for the actual selected T3 body

Every copied body expands the same actual auxiliary subsystem. Its
reduced coordinate witnesses pull back to every glued variable, including
names unused by the selected body. This uses actual global subdirectness,
not merely one-consistency.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover FreeSystemGluing

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable local instance gluedSubdirectGadgetFintype (root : Fin m) :
    Fintype (GadgetVariable F root) := Fintype.ofFinite _

noncomputable local instance gluedSubdirectNameDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B) :
    DecidableEq (Parented.Variables (auxiliaryGluedBodies F root hk hcycle r i K)) := Classical.decEq _

set_option maxHeartbeats 1000000 in
theorem auxiliaryGluedBody_minimal_subdirect
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 2≤k)
    (root : Fin m) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root (by omega) hcycle r).Index)
    (K : AuxiliaryKeyFamily F root (by omega) hcycle r i B)
    (hinj : ∀ q,Function.Injective (P.constraint q).scope)
    (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hne : ((F.componentSystem root).restrictedSolutions (A.relative B)).Nonempty)
    (s : K.relations) :
    ((Parented.body (auxiliaryGluedBodies F root (by omega) hcycle r i K) s).toScoped.withDomains
      (fun z => B.domains (gadgetParent F root (by omega) hcycle r i
        (Parented.parent (auxiliaryGluedBodies F root (by omega) hcycle r i K) z)))).HasSubdirectSolutions := by
  classical
  let C := auxiliaryGluedBodies F root (by omega) hcycle r i K
  have hcover : ExpandedCovering (auxiliaryBody F root (by omega) hcycle r i)
      (Parented.parent C) (Parented.body C s) :=
    Parented.body_expanded C _ (auxiliaryGluedBodies_expanded_body F root (by omega) hcycle r i K hinj) s
  have hsubAux := auxiliaryBody_minimal_subdirect F hmin root hk hcycle r i
    (fun _ => Finset.mem_univ _) hw hsub hne
  apply ((Parented.body C s).toScoped_withDomains_hasSubdirectSolutions_iff _
    (fun z => hmin.1.1 (gadgetParent F root (by omega) hcycle r i (Parented.parent C z)))).mpr
  exact hcover.restricted_subdirect (fun z => A.relative B (gadgetParent F root (by omega) hcycle r i z)) hsubAux

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
