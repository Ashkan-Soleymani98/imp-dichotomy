import ImpDichotomy.CSP.StructuralChainIntersections
import ImpDichotomy.CSP.StrategyDomainChains

/-! # PC targets in actual domain algebras along non-PC strategies -/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}
    {P : ScopedInstance X D}

def coordinateChain (S : ReductionStrategy P w) (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (x : X) (hx : x ∈ P.vars) : StructuralChain ((S.stages 0).operation x) S.length where
  stages := fun j => S.coordinateDomains (fun _ : Unit => x) j ()
  closed := fun j => S.coordinateDomains_closed (fun _ : Unit => x) j ()
  initial := Set.eq_univ_of_forall (fun a => a.property)
  kinds := S.kinds
  subset := fun j a ha => (S.step j).1 x ha
  step := fun j => ((S.domainChain hw hr (fun _ : Unit => x) (fun _ => hx)).step j).coordinate ()

theorem pc_target_coordinate_persists (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) (hkinds : ∀ i, S.kinds i ≠ .pc)
    (top : ClosedDomains (X := X) w) (hsub : (S.stages 0).subset top)
    (x : X) (hx : x ∈ P.vars)
    (htop : IsPCSubuniverse ((S.stages 0).operation x) ((S.stages 0).relative top x))
    (hne : (top.domains x).Nonempty) (j : Fin (S.length + 1)) :
    IsPCSubuniverse ((S.stages j).operation x) ((S.stages j).relative top x) ∧
      ((S.stages j).domains x ∩ top.domains x).Nonempty := by
  classical
  let chain := S.coordinateChain hw hr x hx
  have hw0 := restrictedOperation_isSpecialWeakNearUnanimity ((S.stages 0).closed x) hw
  have htargetNe : ((S.stages 0).relative top x).Nonempty := by
    obtain ⟨a,ha⟩ := hne
    exact ⟨⟨a,hsub x ha⟩,ha⟩
  have hchainNe : ∀ i, (chain.stages i).Nonempty := by
    intro i
    obtain ⟨a,ha⟩ := S.nonempty i x hx
    have ha0 : a ∈ (S.stages 0).domains x := by
      rw [S.initial]
      exact S.stage_subset_original i x ha
    exact ⟨⟨a,ha0⟩,ha⟩
  have hmeet := chain.intersection_nonempty_of_different_kinds hw0 hr
    (kind := .pc) htop htargetNe hchainNe hkinds j
  have htransport := chain.transport_of_nonempty hw0 hr (kind := .pc) htop j hmeet
  let f : OperationHom ((S.stages j).operation x) (restrictedOperation (chain.closed j)) :=
    { toFun := fun a => ⟨⟨a.val, by
        rw [S.initial]
        exact S.stage_subset_original j x a.property⟩,a.property⟩
      map_operation := fun _ => Subtype.ext (Subtype.ext rfl) }
  have hf : Function.Surjective f := by
    intro a
    exact ⟨⟨a.val.val,a.property⟩,Subtype.ext (Subtype.ext rfl)⟩
  refine ⟨IsPCSubuniverse.preimage_of_surjective f hf
    (restrictedOperation_isSpecialWeakNearUnanimity ((S.stages j).closed x) hw) htransport,?_⟩
  obtain ⟨a,haT,haS⟩ := hmeet
  exact ⟨a.val,Finset.mem_inter.mpr ⟨haS,haT⟩⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
