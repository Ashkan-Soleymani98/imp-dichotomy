import ImpDichotomy.CSP.CollapsedGadgetSolutions
import ImpDichotomy.CSP.AuxiliaryDiagonalCorners
import ImpDichotomy.CSP.FiniteTupleCrossings

/-!
# The actual auxiliary-coordinate family of the collapsed Υ row

Only the explicitly indexed y-names can change on the free boundary when
the prime/auxiliary collapse is applied and u₂ is diagonalized. Old and
double-prime names retain their supplied values. Thus the finite crossing
lemma applies to the actual auxiliary names, with no supplied tuple
agreement or arbitrary coordinate enumeration.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def auxiliaryCoordinate (root : Fin m) (j : Fin (F.outsideRecords root).length) :
    auxiliaryFreeNames F root :=
  ⟨.inl (.inr (.inr j)), (mem_auxiliaryFreeNames_iff F root _).mpr not_false⟩

omit [DecidableEq X] in
theorem auxiliaryCoordinate_injective (root : Fin m) : Function.Injective (auxiliaryCoordinate F root) := by
  intro i j hij
  exact Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val hij)))

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra AlgebraicReductions Relations ScopedInstance OrbitCover

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {m k : ℕ} {v : (Fin k → D) → D}
  {A B : ClosedDomains (X := X) v}
  {P : System X (fun x => (A.domains x : Set D)) m}
  [∀ q, DecidableEq (P.constraint q).Index]
  (F : ForkData P (fun x => A.operation x))

noncomputable def gadgetOriginalRead (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D)) :
    ∀ x, (A.domains x : Set D) := fun x => a (.inl (.inl x))

noncomputable def collapsedOpenGadgetAssignment (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D)) :
    ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D) :=
  collapsedGadgetAssignment F root hk hcycle r i
    (BridgeInsertion.oldRead _ _ _ a) (a (.inr 1))

theorem collapsedOpenGadgetAssignment_domains (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z)) :
    ∀ z, ((collapsedOpenGadgetAssignment F root hk hcycle r i a) z).val ∈
      B.domains (gadgetParent F root hk hcycle r i z) :=
  collapsedGadgetAssignment_domains F root hk hcycle r i
    (BridgeInsertion.oldRead _ _ _ a) (a (.inr 1)) (A.relative B)
    (fun y => haB (.inl y)) (haB (.inr 1))

noncomputable def collapsedAuxiliaryBoundaryTuple (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z)) :
    BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z)) (auxiliaryFreeNames F root) :=
  auxiliaryBoundaryTuple F root hk hcycle r i (collapsedOpenGadgetAssignment F root hk hcycle r i a)
    (collapsedOpenGadgetAssignment_domains F root hk hcycle r i a haB)

theorem collapsedAuxiliaryBoundary_mem_cover (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z))
    (hΩ : gadgetOriginalRead F root hk hcycle r i a ∈ (F.componentSystem root).Solutions)
    (hdiag : ((gadgetOriginalRead F root hk hcycle r i a
      (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      gadgetOriginalRead F root hk hcycle r i a
      (parent F root ((selectedConstraint F root hk hcycle r).scope i))), (a (.inr 1),a (.inr 1))) ∈
        selectedAlignedBridge F root hk hcycle r i)
    (C : Presentation (auxiliaryBody F root hk hcycle r i).namedInstance
      (fun z : auxiliaryFreeNames F root => z.val)) :
    collapsedAuxiliaryBoundaryTuple F root hk hcycle r i a haB ∈ C.relation
      (fun z => B.domains (gadgetParent F root hk hcycle r i z)) := by
  apply auxiliaryBoundaryTuple_mem_cover F root hk hcycle r i
    (collapsedOpenGadgetAssignment F root hk hcycle r i a)
    (collapsedOpenGadgetAssignment_domains F root hk hcycle r i a haB)
  exact collapsedGadgetAssignment_body_solution_of_parent_diagonal F root hk hcycle r i
    (BridgeInsertion.oldRead _ _ _ a) (a (.inr 1)) hΩ hdiag

theorem auxiliaryDiagonal_eq_collapsed_outside_auxiliary (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z)) :
    ∀ z, z ∉ Set.range (auxiliaryCoordinate F root) →
      diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB z =
        collapsedAuxiliaryBoundaryTuple F root hk hcycle r i a haB z := by
  intro z hz
  apply Subtype.ext
  rcases z with ⟨z, hzfree⟩
  cases z with
  | inl y =>
      cases y with
      | inl x => rfl
      | inr y =>
          cases y with
          | inr j => exact (hz ⟨j,rfl⟩).elim
          | inl sx =>
              rcases sx with ⟨side,x⟩
              fin_cases side
              · exact ((mem_auxiliaryFreeNames_iff F root _).mp hzfree rfl).elim
              · rfl
  | inr q =>
      fin_cases q
      · exact ((mem_auxiliaryFreeNames_iff F root _).mp hzfree rfl).elim
      · rfl
      · rfl

theorem collapsedAuxiliary_first_entry (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, (A.domains (gadgetParent F root hk hcycle r i z) : Set D))
    (haB : ∀ z, (a z).val ∈ B.domains (gadgetParent F root hk hcycle r i z))
    (R : Set (BoundaryValues (fun z => B.domains (gadgetParent F root hk hcycle r i z))
      (auxiliaryFreeNames F root)))
    (ha : diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB ∉ R)
    (hb : collapsedAuxiliaryBoundaryTuple F root hk hcycle r i a haB ∈ R) :
    ∃ j : Fin (F.outsideRecords root).length,
      TupleCrossing.prefixTuple (auxiliaryCoordinate F root)
        (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB)
        (collapsedAuxiliaryBoundaryTuple F root hk hcycle r i a haB) (j.val+1) ∈ R ∧
      Function.update (TupleCrossing.prefixTuple (auxiliaryCoordinate F root)
        (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB)
        (collapsedAuxiliaryBoundaryTuple F root hk hcycle r i a haB) (j.val+1))
        (auxiliaryCoordinate F root j)
        (diagonalAuxiliaryBoundaryTuple F root hk hcycle r i a haB (auxiliaryCoordinate F root j)) ∉ R := by
  obtain ⟨j, hj, hfail, _⟩ := TupleCrossing.first_entry (auxiliaryCoordinate F root)
    (auxiliaryCoordinate_injective F root) R _ _
    (auxiliaryDiagonal_eq_collapsed_outside_auxiliary F root hk hcycle r i a haB) ha hb
  exact ⟨j,hj,hfail⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
