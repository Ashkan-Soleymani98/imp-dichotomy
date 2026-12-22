import ImpDichotomy.Complexity.MachineLinkedComponentQueries

/-! # Actual linked-component queries intersected with closed unary pins -/

namespace ImpDichotomy.Complexity.LinkedComponentMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def intersectionEntryEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
  (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))

def intersectionEntry (data : Finset D×(ℕ×List (Finset D))) : Finset D :=
  data.1∩DomainTableMachine.lookup data.2

noncomputable def intersectionEntryComputableInPolyTime :
    TM2ComputableInPolyTime (intersectionEntryEncoding (D := D))
      (DomainTableMachine.elementEncoding (D := D)) intersectionEntry := by
  let ec := ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D))
  have hs := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) ec
  have hc := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) ec
  have hp := MachineComposition.comp hc (DomainTableMachine.lookupComputableInPolyTime (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hp)
    (FiniteEncodedFunctionMachine.computableInPolyTime
      (ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)))
      (DomainTableMachine.elementEncoding (D := D)) (∅ : Finset D) ∅
      (fun pair : Finset D×Finset D => pair.1∩pair.2))

def intersectDomains (data : List (Finset D)×List (Finset D)) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom intersectionEntry data.2 0 data.1

noncomputable def intersectDomainsComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D)))
      (DomainTableMachine.encoding (D := D)) intersectDomains :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (DomainTableMachine.elementEncoding (D := D)) (DomainTableMachine.encoding (D := D))
    intersectionEntry intersectionEntryComputableInPolyTime

theorem intersectDomains_ofFn (S T : CSP.Domains (Fin n) D) :
    intersectDomains (List.ofFn S,List.ofFn T)=List.ofFn (fun x => S x∩T x) := by
  rw [intersectDomains,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  simp only [intersectionEntry,Nat.zero_add,DomainTableMachine.lookup_ofFn]

def pinnedEncoding := ProductMachine.encoding (encoding (D := D)) (DomainTableMachine.encoding (D := D))

noncomputable def pinnedQuery
    (data : (ScopedInstanceMachine.Data (D := D)×(ℕ×D))×List (Finset D)) :
    ScopedInstanceMachine.Data (D := D) :=
  (PruneUnusedVariableMachine.activeNames data.1.1,
    (intersectDomains (component data.1,data.2),data.1.1.2.2))

noncomputable def pinnedQueryComputableInPolyTime :
    TM2ComputableInPolyTime (pinnedEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) pinnedQuery := by
  have hi := productFirstTotalComputableInPolyTime (encoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hp := productSecondTotalComputableInPolyTime (encoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hr := MachineComposition.comp hi (productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (NumberedPinMachine.pinEncoding (D := D)))
  have hv := MachineComposition.comp hr (PruneUnusedVariableMachine.activeNamesComputableInPolyTime (D := D))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp hi (computableInPolyTime (D := D))
  have hpins := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hp)
    (intersectDomainsComputableInPolyTime (D := D))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hpins hc)

theorem pinnedQuery_represents (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (root : Fin n) (a : D) (ha : a∈P.domains root) (pins : CSP.Domains (Fin n) D) :
    ScopedInstanceMachine.Represents
      (P.pruneUnused.withDomains (fun x =>
        CSP.ValueComponentPropagation.reachableSets P.valueEdges (CSP.ScopedInstance.componentSeed root a) x∩pins x))
      (pinnedQuery ((raw,(root.val,a)),List.ofFn pins)) := by
  refine ⟨PruneUnusedVariableMachine.activeNames_represents P raw hraw,?_,hraw.2.2⟩
  change intersectDomains (component (raw,(root.val,a)),List.ofFn pins)=_
  rw [component_of_represents P hP raw hraw root a ha,intersectDomains_ofFn]
  rfl

end ImpDichotomy.Complexity.LinkedComponentMachine
