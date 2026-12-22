import ImpDichotomy.CSP.StructuralChainIntersections
import ImpDichotomy.CSP.StrategyDomainChains
import ImpDichotomy.CSP.StructuralDomainIntersections

/-! # Actual PC intersection certificates along a displayed strategy

The intermediate linear classes may have new centers. The PC predicate
is transported through the actual intersection algebras, using an actual
nonempty intersection at the requested stage. Only the final ordinary PC
reduction asks for the final absence of binary absorbers and centers.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance X D}

def coordinateStructuralChain (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (x : X) (hx : x∈P.vars) :
    StructuralChain ((S.stages 0).operation x) S.length :=
  let T := S.domainChain hw hr (fun _ : Unit => x) (fun _ => hx)
  { stages := fun j => T.domains j ()
    closed := fun j => T.closed j ()
    initial := T.initial ()
    kinds := T.kinds
    subset := fun j => T.subset j ()
    step := fun j => (T.step j).coordinate () }

theorem pc_relative_through_history (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (H : ClosedDomains (X := X) w)
    (hPC : ∀ x∈P.vars,IsPCSubuniverse ((S.stages 0).operation x) ((S.stages 0).relative H x))
    (j : Fin (S.length+1)) (x : X) (hx : x∈P.vars)
    (hne : (H.domains x∩(S.stages j).domains x).Nonempty) :
    IsPCSubuniverse ((S.stages j).operation x) ((S.stages j).relative H x) := by
  classical
  let T := S.coordinateStructuralChain hw hr x hx
  have htype : HasStructuralType .pc ((S.stages 0).operation x) ((S.stages 0).relative H x) := hPC x hx
  have hne' : ((S.stages 0).relative H x∩T.stages j).Nonempty := by
    obtain ⟨a,ha⟩ := hne
    have ha0 : a∈(S.stages 0).domains x := by
      rw [S.initial]
      exact S.stage_subset_original j x (Finset.mem_inter.mp ha).2
    exact ⟨⟨a,ha0⟩,(Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp ha).2⟩
  have ht := T.transport_of_nonempty
    (restrictedOperation_isSpecialWeakNearUnanimity ((S.stages 0).closed x) hw) hr htype j hne'
  let f : OperationHom ((S.stages j).operation x) (restrictedOperation (T.closed j)) := {
    toFun := fun a => ⟨⟨a.val,by
      rw [S.initial]
      exact S.stage_subset_original j x a.property⟩,a.property⟩
    map_operation := fun _ => Subtype.ext (Subtype.ext rfl)
  }
  have hf : Function.Surjective f := by
    intro a
    exact ⟨⟨a.val.val,a.property⟩,Subtype.ext (Subtype.ext rfl)⟩
  exact IsPCSubuniverse.preimage_of_surjective f hf
    (restrictedOperation_isSpecialWeakNearUnanimity _ hw) ht

theorem pc_intersection_reduction_of_final_no_obstructions (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (H : ClosedDomains (X := X) w)
    (hPC : ∀ x∈P.vars,IsPCSubuniverse ((S.stages 0).operation x) ((S.stages 0).relative H x))
    (j : Fin (S.length+1))
    (hne : ∀ x∈P.vars,(H.domains x∩(S.stages j).domains x).Nonempty)
    (hno : ∀ x∈P.vars,NoProperBinaryAbsorber ((S.stages j).operation x) ∧
      NoProperCenter ((S.stages j).operation x)) :
    HasReductionType P .pc (S.stages j) (H.inter (S.stages j)) := by
  refine ⟨fun _ => Finset.inter_subset_right,?_⟩
  intro x hx
  refine ⟨(hno x hx).1,(hno x hx).2,?_⟩
  have heq : (S.stages j).relative (H.inter (S.stages j)) x=(S.stages j).relative H x := by
    ext a
    simp only [ClosedDomains.relative,ClosedDomains.inter,Set.mem_setOf_eq,Finset.mem_inter]
    exact and_iff_left a.property
  rw [heq]
  exact S.pc_relative_through_history hw hr H hPC j x hx (hne x hx)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
