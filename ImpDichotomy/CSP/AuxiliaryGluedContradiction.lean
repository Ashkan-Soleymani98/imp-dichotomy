import ImpDichotomy.CSP.AuxiliaryGluedSubdirect
import ImpDichotomy.CSP.ParentedFiniteDomains

/-! # Literal key-family impossibility excludes a reduced glued solution -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover FreeSystemGluing

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

omit [DecidableEq D] in
set_option maxHeartbeats 1500000 in
theorem auxiliaryGluedWhole_restricted_unsatisfiable
    (hBA : A.subset B) (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B) (s : K.relations) :
    (NativeParallelogram.whole
        (Parented.body (auxiliaryGluedBodies F root hk hcycle r i K) s)
        (Parented.background (auxiliaryGluedBodies F root hk hcycle r i K) s
          (auxiliaryBackground F root hk hcycle r i))).restrictedSolutions
      (fun z => A.relative B (gadgetParent F root hk hcycle r i
        (Parented.parent (auxiliaryGluedBodies F root hk hcycle r i K) z)))=∅ := by
  classical
  let C := auxiliaryGluedBodies F root hk hcycle r i K
  let gp := gadgetParent F root hk hcycle r i
  let Q := auxiliaryBackground F root hk hcycle r i
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  let raw := fun z => (Parented.carrierEquiv C z).symm (t z)
  have hraw := (Parented.codedWhole_solution_iff C s Q t).mp ht.1
  have hall := (selectedWhole_solutions_iff (A := fun z => (A.domains (gp z) : Set D))
    (fun z : auxiliaryFreeNames F root => z.val) (fun j => (C j).bundle) s Q raw).mp hraw
  let a : BoundaryValues (fun z => B.domains (gp z)) (auxiliaryFreeNames F root) :=
    fun z => ⟨(t (.inl z.val)).val,ht.2 (.inl z.val)⟩
  apply K.impossible
  refine ⟨a,?_,?_⟩
  · apply (Q.namedBoundary_iff (fun z => B.domains (gp z))
      (fun z => hBA (gp z)) (auxiliaryFreeNames F root) a).mpr
    refine ⟨readBackground (A := fun z => (A.domains (gp z) : Set D))
      (fun z : auxiliaryFreeNames F root => z.val) (fun j => (C j).bundle) raw,hall.2,?_,?_⟩
    · exact fun z => ht.2 (.inl z)
    · exact fun _ => rfl
  · intro j
    let row := readBody (A := fun z => (A.domains (gp z) : Set D))
      (fun z : auxiliaryFreeNames F root => z.val) (fun j => (C j).bundle) j raw
    refine ⟨fun x => (row x).val,?_,?_,?_⟩
    · exact ((K.cover j).domainSystem_solution_iff (fun z => A.domains (gp z)) row).mp (hall.1 j)
    · exact Parented.coded_readBody_respects C (fun z => B.domains (gp z)) t ht.2 j
    · intro z
      have hv := Parented.coded_readBody_value C j ((K.cover j).free z) t
      rw [show copyName (A := fun z => (A.domains (gp z) : Set D))
          (fun z : auxiliaryFreeNames F root => z.val) (fun j => (C j).bundle) j ((K.cover j).free z)=
          .inl z.val from copyName_free (A := fun z => (A.domains (gp z) : Set D))
            (fun z : auxiliaryFreeNames F root => z.val) (fun j => (C j).bundle) j z] at hv
      exact hv

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
