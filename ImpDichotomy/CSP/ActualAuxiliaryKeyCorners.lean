import ImpDichotomy.CSP.CertifiedGuardedOpenWitnesses
import ImpDichotomy.CSP.KeyRelationCorners

/-!
# Actual key-family corners in source 2330--32

The certified open row, actual background, collapsed body row and actual
auxiliary-coordinate scan construct the selected key relation and its
two-coordinate obstruction. No key-family, keyness, tuple membership,
component solution or coordinate agreement is supplied as a premise.
The local optimal diagonal pair remains an explicit input to this leaf;
the Case-2 path theorem derives it from the source hypotheses.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D}
  {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q, DecidableEq (P.constraint q).Index]
  (F : ForkData P (fun x => A.operation x))

abbrev AuxiliaryKeyFamily (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (B : ClosedDomains (X := X) v) :=
  KeyFamily (auxiliaryBody F root hk hcycle r i).namedInstance
    (fun z => B.domains (gadgetParent F root hk hcycle r i z))
    (fun z : auxiliaryFreeNames F root => z.val)
    (boundaryRelation (auxiliaryBackground F root hk hcycle r i).namedInstance
      (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root))

set_option maxHeartbeats 800000 in
theorem exists_actual_auxiliary_key_corners (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) (hBA : A.subset B)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => A.relative B (parent F root z)) = ∅)
    (W : CertifiedOpenWitness F root hk hcycle r i (A.relative B))
    (hdiag : ((gadgetOriginalRead F root hk hcycle r i W.assignment
      (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      gadgetOriginalRead F root hk hcycle r i W.assignment
      (parent F root ((selectedConstraint F root hk hcycle r).scope i))),
      (W.assignment (.inr 1),W.assignment (.inr 1))) ∈ selectedAlignedBridge F root hk hcycle r i) :
    ∃ K : AuxiliaryKeyFamily F root hk hcycle r i B, ∃ s : K.relations,
      let G := fun z => B.domains (gadgetParent F root hk hcycle r i z)
      let R := (K.cover s).relation G
      ∃ j : Fin (F.outsideRecords root).length, auxiliaryU2 F root ≠ auxiliaryCoordinate F root j ∧
        ∃ a : BoundaryValues G (auxiliaryFreeNames F root), a ∈ R ∧
          Function.update a (auxiliaryCoordinate F root j)
            (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
              (auxiliaryCoordinate F root j)) ∉ R ∧
          ∃ β : BoundaryValues G (auxiliaryFreeNames F root), β ∉ R ∧
            ∃ x : G (auxiliaryU2 F root).val, ∃ y : G (auxiliaryCoordinate F root j).val,
              Function.update β (auxiliaryU2 F root) x ∈ R ∧
              Function.update β (auxiliaryCoordinate F root j) y ∈ R := by
  classical
  have hafter : ((prefixSystem F root hk hcycle (r.val+1)).restrictedSolutions
      (fun z => A.relative B (parent F root z))).Nonempty := ⟨_,W.after_solution⟩
  obtain ⟨K⟩ := auxiliaryBody_exists_keyFamily F root hk hcycle r i hinj hBA hbefore hafter
  obtain ⟨s,hmissing,hopen⟩ := keyFamily_omits_diagonal_of_open F root hk hcycle r i hBA K
    W.assignment W.open_solution.2 W.open_solution.1
  let G := fun z => B.domains (gadgetParent F root hk hcycle r i z)
  let R := (K.cover s).relation G
  have hcollapsed : collapsedAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2 ∈ R :=
    collapsedAuxiliaryBoundary_mem_cover F root hk hcycle r i W.assignment W.open_solution.2
      (open_old_component_solution F root hk hcycle r i W.assignment W.open_solution.1) hdiag (K.cover s)
  obtain ⟨j,hj,hfail⟩ := collapsedAuxiliary_first_entry F root hk hcycle r i W.assignment
    W.open_solution.2 R hmissing hcollapsed
  let a := TupleCrossing.prefixTuple (auxiliaryCoordinate F root)
    (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2)
    (collapsedAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2) (j.val+1)
  have hoff : Function.update (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2)
      (auxiliaryU2 F root) (auxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
        (auxiliaryU2 F root)) ∈ R :=
    auxiliaryDiagonal_repaired_by_open F root hk hcycle r i W.assignment W.open_solution.2 hopen
  have hback : Function.update (Function.update
      (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2)
      (auxiliaryU2 F root) (auxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
        (auxiliaryU2 F root))) (auxiliaryU2 F root)
      (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i W.assignment W.open_solution.2
        (auxiliaryU2 F root)) ∉ R := by
    rw [Function.update_idem,Function.update_eq_self]
    exact hmissing
  have hkey : IsKey R := ⟨K.keyTuple s,K.key s⟩
  obtain ⟨β,hβ,x,y,hx,hy⟩ := hkey.common_two_repairs (auxiliaryU2 F root)
    (auxiliaryCoordinate F root j) hoff hj hback hfail
  have hne : auxiliaryU2 F root ≠ auxiliaryCoordinate F root j := by
    intro h
    exact Sum.noConfusion (congrArg Subtype.val h)
  exact ⟨K,s,j,hne,a,hj,hfail,β,hβ,x,y,hx,hy⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
