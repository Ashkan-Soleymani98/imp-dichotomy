import ImpDichotomy.CSP.ParentedComposedCovers
import ImpDichotomy.CSP.AuxiliaryCoverExpansion
import ImpDichotomy.CSP.ExpandedRestrictedSubdirect
import ImpDichotomy.CSP.NativeRestrictedSubdirectCompleteness
import ImpDichotomy.CSP.ActualAuxiliaryKeyCorners

/-! # Actual finite native body/background systems for the T3 key family -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover
open FreeSystemGluing

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable def auxiliaryGluedBodies (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B) (s : K.relations) :
    Parented.Body (fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
      id (fun z : auxiliaryFreeNames F root => z.val) where
  Variables := (K.cover s).carrier
  finite := @Fintype.ofFinite _ (K.cover s).finite
  parent := (K.cover s).parent
  count := (K.cover s).problem.constraints.length
  system := (K.cover s).domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))
  free := (K.cover s).free
  free_injective := by
    intro a b hab
    apply Subtype.val_injective
    exact ((K.cover s).parent_free a).symm.trans
      ((congrArg (K.cover s).parent hab).trans ((K.cover s).parent_free b))
  parent_free := (K.cover s).parent_free

variable (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B)

omit [DecidableEq D] in
theorem auxiliaryGluedBodies_expanded_body
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) (s : K.relations) :
    ExpandedCovering (auxiliaryBody F root hk hcycle r i)
      (auxiliaryGluedBodies F root hk hcycle r i K s).parent
      (auxiliaryGluedBodies F root hk hcycle r i K s).system := by
  exact (K.cover s).domainSystem_expanded (auxiliaryBody_scope_injective F root hk hcycle r i hinj)

omit [DecidableEq D] in
theorem auxiliaryGluedBodies_expanded_original
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) (s : K.relations) :
    ExpandedCovering P
      (fun y => gadgetParent F root hk hcycle r i ((auxiliaryGluedBodies F root hk hcycle r i K s).parent y))
      (auxiliaryGluedBodies F root hk hcycle r i K s).system :=
  auxiliaryCover_expanded_original F root hk hcycle r i (K.cover s) hinj

omit [DecidableEq D] in
theorem auxiliaryGluedWhole_expanded_original
    (hinj : ∀ q,Function.Injective (P.constraint q).scope) (s : K.relations) :
    ExpandedCovering P
      (fun z => gadgetParent F root hk hcycle r i
        (Parented.parent (auxiliaryGluedBodies F root hk hcycle r i K) z))
      (NativeParallelogram.whole
        (Parented.body (auxiliaryGluedBodies F root hk hcycle r i K) s)
        (Parented.background (auxiliaryGluedBodies F root hk hcycle r i K) s
          (auxiliaryBackground F root hk hcycle r i))) := by
  exact Parented.whole_composed_expanded (gadgetParent F root hk hcycle r i)
    (auxiliaryGluedBodies F root hk hcycle r i K) P
    (auxiliaryGluedBodies_expanded_original F root hk hcycle r i K hinj) s
    (auxiliaryBackground F root hk hcycle r i)
    (auxiliaryBackground_expanded_original F root hk hcycle r i hinj)

omit [DecidableEq D] in
theorem auxiliaryGluedParent_surjective :
    Function.Surjective (fun z => gadgetParent F root hk hcycle r i
      (Parented.parent (auxiliaryGluedBodies F root hk hcycle r i K) z)) := by
  intro x
  exact ⟨.inl (auxiliaryOldFreeName F root x).val,rfl⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
