import ImpDichotomy.CSP.AuxiliaryGluedContradiction
import ImpDichotomy.CSP.ParentedSubsetValues
import ImpDichotomy.CSP.NativeSelectedBodyRelations
import ImpDichotomy.CSP.NativeFreeSystemAssembly

/-! # Actual presentation boundary rows inside the literal T3 gluing -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover FreeSystemGluing

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable local instance auxRelationsGadgetFintype (root : Fin m) :
    Fintype (GadgetVariable F root) := Fintype.ofFinite _

noncomputable local instance auxRelationsNameDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B) :
    DecidableEq (Parented.Variables (auxiliaryGluedBodies F root hk hcycle r i K)) := Classical.decEq _

variable (hBA : A.subset B) (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B)

noncomputable def auxiliaryBoundaryInclusion
    (a : BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root)) :
    ∀ z : auxiliaryFreeNames F root,(A.domains (gadgetParent F root hk hcycle r i z.val) : Set D) :=
  fun z => ⟨(a z).val,hBA _ (a z).property⟩

omit [DecidableEq D] in
set_option maxHeartbeats 1000000 in
theorem auxiliaryCover_mem_bodyRowRelation (s : K.relations)
    {a : BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root)}
    (ha : a∈(K.cover s).relation (fun z => B.domains (gadgetParent F root hk hcycle r i z))) :
    auxiliaryBoundaryInclusion F hBA root hk hcycle r i a∈
      bodyRowRelation (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
        (fun z : auxiliaryFreeNames F root => z.val)
        (fun j => (auxiliaryGluedBodies F root hk hcycle r i K j).bundle) s
        (fun z => Parented.carrierEquiv (auxiliaryGluedBodies F root hk hcycle r i K) z ⁻¹'
          {b | b.val∈B.domains (gadgetParent F root hk hcycle r i
            (Parented.parent (auxiliaryGluedBodies F root hk hcycle r i K) z))}) := by
  classical
  let C := auxiliaryGluedBodies F root hk hcycle r i K
  let gp := gadgetParent F root hk hcycle r i
  obtain ⟨ψ,hψ,hψD,hψfree⟩ := ha
  let row : ∀ x,(A.domains (gp ((K.cover s).parent x)) : Set D) :=
    fun x => ⟨ψ x,hBA _ (hψD x)⟩
  refine ⟨row,?_,?_,?_⟩
  · exact ((K.cover s).domainSystem_solution_iff (fun z => A.domains (gp z)) row).mpr hψ
  · exact Parented.copyEquiv_respects C (fun z => B.domains (gp z)) s row hψD
  · intro z
    apply Subtype.ext
    exact (Parented.boundaryEquiv_value C s z (row ((K.cover s).free z))).trans (hψfree z)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
