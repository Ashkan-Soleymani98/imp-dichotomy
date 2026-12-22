import ImpDichotomy.CSP.AuxiliaryKeyBridgeData
import ImpDichotomy.CSP.PCKeyInstanceBridges
import ImpDichotomy.CSP.StructuralFamilyPullbacks

/-! # Source 8.23 on actual auxiliary covers for all four minimal reduction types -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable local instance auxMinimalKeyCarrierDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) : DecidableEq C.carrier := Classical.decEq _

noncomputable local instance auxMinimalKeyIndexDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (t : Fin C.problem.constraints.length) :
    DecidableEq ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).Index :=
  inferInstanceAs (DecidableEq (Fin ((auxiliaryBody F root hk hcycle r i).namedLanguage.arity
    (C.problem.constraints.get t).symbol)))

set_option maxHeartbeats 2000000 in
theorem auxiliaryCoverKeyData_bridge
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hw : IsSpecialWeakNearUnanimity v) (harity : 2≤k)
    (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (C : AuxiliaryPresentation F root hk hcycle r i) (j : Fin (F.outsideRecords root).length)
    (K : AuxiliaryCoverKeyData F (A := A) (B := B) root hk hcycle r i C j) :
    ∃ Z, IsBridge K.left K.right Z ∧ bridgeDiagonal Z =
      binaryProjection (C.domainSystem
        (fun z => A.domains (gadgetParent F root hk hcycle r i z))).Solutions
        (C.free (auxiliaryU2 F root)) (C.free (auxiliaryCoordinate F root j)) := by
  classical
  letI : Finite C.carrier := C.finite
  letI : Fintype C.carrier := Fintype.ofFinite C.carrier
  letI (t : Fin C.problem.constraints.length) :
      DecidableEq ((C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z))).constraint t).Index :=
    inferInstanceAs (DecidableEq (Fin ((auxiliaryBody F root hk hcycle r i).namedLanguage.arity
      (C.problem.constraints.get t).symbol)))
  let f := fun y => gadgetParent F root hk hcycle r i (C.parent y)
  have hparent : ∀ y,f y ∈ P.toScoped.vars := fun _ => Finset.mem_univ _
  have hP := auxiliaryBody_cover_preserved F (B := A) root hk hcycle r i C
  have hW : ∀ y,IsSpecialWeakNearUnanimity (A.operation (f y)) :=
    fun y => restrictedOperation_isSpecialWeakNearUnanimity (A.closed (f y)) hw
  have hfamily := hmin.1.coordinate_family f hparent
  cases kind with
  | absorbing =>
      obtain ⟨hclosed,term,hterm⟩ := hfamily
      have hD : ∀ y,BinaryAbsorbs (A.operation (f y)) Set.univ (A.relative B (f y)) :=
        fun y => ⟨Set.subset_univ _,isSubuniverse_univ _,hclosed y,term,hterm y⟩
      exact ⟨_,K.absorbing_key_bridge hP (fun y => (hW y).1.1) hD term hterm⟩
  | central =>
      exact ⟨_,K.central_key_bridge hP harity hfamily⟩
  | pc =>
      exact ⟨_,K.pc_key_bridge hP hW harity
        (fun y => (hmin.1.2 (f y) (hparent y)).2.1)
        (fun y => hmin.2 (f y) (hparent y))⟩
  | linear =>
      exact ⟨_,LinearTags.key_bridge
        (C.domainSystem (fun z => A.domains (gadgetParent F root hk hcycle r i z)))
        (fun y => A.operation (f y)) hP (fun y => (hW y).1) harity K.ambient_subdirect
        K.scope_injective _ (fun y => hmin.2 (f y) (hparent y)) _ _ _ K.distinct
        K.reduced_rectangular K.reduced_subdirect K.reduced_key K.left_irreducible K.right_irreducible
        K.left_stable K.right_stable K.left_tuple K.right_tuple K.left_mem K.right_mem
        K.left_alternative K.right_alternative K.left_failure K.right_failure
        K.left_cover_pair K.right_cover_pair⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
