import ImpDichotomy.CSP.AuxiliaryGluedRelations

/-! # Actual unchanged-background rows from the concrete key-family witnesses -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations ScopedInstance OrbitCover FreeSystemGluing

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {m k : ℕ} {v : (Fin k → D) → D} {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q,DecidableEq (P.constraint q).Index] (F : ForkData P (fun x => A.operation x))

noncomputable local instance auxBackgroundGadgetFintype (root : Fin m) :
    Fintype (GadgetVariable F root) := Fintype.ofFinite _

noncomputable local instance auxBackgroundNameDecidableEq (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B) :
    DecidableEq (Parented.Variables (auxiliaryGluedBodies F root hk hcycle r i K)) := Classical.decEq _

omit [DecidableEq D] in
set_option maxHeartbeats 1500000 in
theorem auxiliaryBackground_mem_backgroundRowRelation
    (hBA : A.subset B) (root : Fin m) (hk : 0<k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (K : AuxiliaryKeyFamily F root hk hcycle r i B) (s : K.relations)
    {a b : BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root)}
    (haQ : a∈boundaryRelation (auxiliaryBackground F root hk hcycle r i).namedInstance
      (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root))
    (hother : ∀ j : K.relations,j≠s → a∈(K.cover j).relation (fun z => B.domains (gadgetParent F root hk hcycle r i z)))
    (hb : b∈(K.cover s).relation (fun z => B.domains (gadgetParent F root hk hcycle r i z))) :
    auxiliaryBoundaryInclusion F hBA root hk hcycle r i a∈
      backgroundRowRelation (A := fun z => (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
        (fun z : auxiliaryFreeNames F root => z.val)
        (fun j => (auxiliaryGluedBodies F root hk hcycle r i K j).bundle) s
        (auxiliaryBackground F root hk hcycle r i)
        (fun z => Parented.carrierEquiv (auxiliaryGluedBodies F root hk hcycle r i K) z ⁻¹'
          {b | b.val∈B.domains (gadgetParent F root hk hcycle r i
            (Parented.parent (auxiliaryGluedBodies F root hk hcycle r i K) z))}) := by
  classical
  let C := auxiliaryGluedBodies F root hk hcycle r i K
  let gp := gadgetParent F root hk hcycle r i
  let Q := auxiliaryBackground F root hk hcycle r i
  let boundary := fun z : auxiliaryFreeNames F root => z.val
  let current := fun z => Parented.carrierEquiv C z ⁻¹'
    {b | b.val∈B.domains (gp (Parented.parent C z))}
  let boundaries := fun j : K.relations => if j=s then b else a
  have hmem (j : K.relations) : boundaries j∈(K.cover j).relation (fun z => B.domains (gp z)) := by
    by_cases hj : j=s
    · subst j
      simpa only [boundaries,if_pos rfl] using hb
    · simpa only [boundaries,if_neg hj] using hother j hj
  choose ψ hψsol hψdom hψfree using hmem
  let rows := fun (j : K.relations) x => (⟨ψ j x,hBA _ (hψdom j x)⟩ :
    (A.domains (gp ((K.cover j).parent x)) : Set D))
  obtain ⟨q,hq,hqdom,hqfree⟩ := (Q.namedBoundary_iff (fun z => B.domains (gp z))
    (fun z => hBA (gp z)) (auxiliaryFreeNames F root) a).mp haQ
  let t := assemble (A := fun z => (A.domains (gp z) : Set D)) boundary (fun j => (C j).bundle) q rows
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · apply (selectedBackground_solutions_iff (A := fun z => (A.domains (gp z) : Set D))
      boundary (fun j => (C j).bundle) s Q t).mpr
    refine ⟨?_,hq⟩
    intro j hj
    have hboundary : ∀ z,(C j).bundle.boundaryEquiv z (rows j ((C j).free z))=q (boundary z) := by
      intro z
      apply Subtype.ext
      rw [Parented.boundaryEquiv_value]
      have h := hψfree j z
      change ψ j ((K.cover j).free z)=(boundaries j z).val at h
      have h' : ψ j ((K.cover j).free z)=(a z).val := by
        simpa only [boundaries,if_neg hj] using h
      exact h'.trans (hqfree z).symm
    rw [readBody_assemble_at (A := fun z => (A.domains (gp z) : Set D))
      boundary (fun j => (C j).bundle) q rows j hboundary]
    exact ((K.cover j).domainSystem_solution_iff (fun z => A.domains (gp z)) (rows j)).mpr (hψsol j)
  · apply assemble_respects (A := fun z => (A.domains (gp z) : Set D))
      boundary (fun j => (C j).bundle) current q
    · exact hqdom
    · intro j
      exact Parented.copyEquiv_respects C (fun z => B.domains (gp z)) j (rows j) (hψdom j)
  · intro z
    apply Subtype.ext
    exact hqfree z

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
