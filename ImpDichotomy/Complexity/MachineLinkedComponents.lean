import ImpDichotomy.Complexity.RepresentedValueEdges

/-! # Actual original-name linked-component domain computation

The initial singleton is intersected with its original domain. All remaining
slots begin empty. The checked value-edge compiler and bounded propagation
then compute the complete actual original constraint-path component.
-/

namespace ImpDichotomy.Complexity.LinkedComponentMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def seedEntryEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
  (ProductMachine.encoding finEncodingNatBool (NumberedPinMachine.pinEncoding (D := D)))

def seedEntry (data : Finset D×(ℕ×(ℕ×D))) : Finset D :=
  if data.2.1=data.2.2.1 then data.1.filter (fun v => v=data.2.2.2) else ∅

noncomputable def seedEntryComputableInPolyTime :
    TM2ComputableInPolyTime (seedEntryEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) seedEntry := by
  let ec := ProductMachine.encoding finEncodingNatBool (NumberedPinMachine.pinEncoding (D := D))
  have hs := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) ec
  have ht := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) ec
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (NumberedPinMachine.pinEncoding (D := D)))
  have hp := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (NumberedPinMachine.pinEncoding (D := D)))
  have hx := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have hv := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D))
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hx) natEqualityComputableInPolyTime
  have hy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hs)
    (FiniteEncodedFunctionMachine.computableInPolyTime
      (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.elementEncoding (D := D)))
      (DomainTableMachine.elementEncoding (D := D)) (∅ : Finset D) ∅
      (fun pair : D×Finset D => pair.2.filter (fun v => v=pair.1)))
  have hn := constantEncodedComputableInPolyTime (seedEntryEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) ∅
  simpa only [seedEntry,Function.comp_def,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator heq hy hn

def seed (data : List (Finset D)×(ℕ×D)) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom seedEntry data.2 0 data.1

noncomputable def seedComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (NumberedPinMachine.pinEncoding (D := D)))
      (DomainTableMachine.encoding (D := D)) seed :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (DomainTableMachine.elementEncoding (D := D)) (NumberedPinMachine.pinEncoding (D := D)) seedEntry seedEntryComputableInPolyTime

theorem seed_ofFn (domains : CSP.Domains (Fin n) D) (root : Fin n) (a : D) (ha : a∈domains root) :
    seed (List.ofFn domains,(root.val,a))=List.ofFn (CSP.ScopedInstance.componentSeed root a) := by
  rw [seed,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  by_cases hx : x=root
  · subst x
    simp only [seedEntry,Nat.zero_add,if_true,CSP.ScopedInstance.componentSeed]
    ext b
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ ha,h⟩⟩
  · have hv : x.val≠root.val := fun h => hx (Fin.ext h)
    simp only [seedEntry,Nat.zero_add,hv,hx,if_false,CSP.ScopedInstance.componentSeed]

def encoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (NumberedPinMachine.pinEncoding (D := D))

noncomputable def component (data : ScopedInstanceMachine.Data (D := D)×(ℕ×D)) : List (Finset D) :=
  LinkedDomainPropagationMachine.stabilize
    (PartitionEdgeMachine.edges (data.1.2.2,data.1.2.1),seed (data.1.2.1,data.2))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (DomainTableMachine.encoding (D := D)) component := by
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (NumberedPinMachine.pinEncoding (D := D))
  have hp := productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (NumberedPinMachine.pinEncoding (D := D))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have he := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd)
    (PartitionEdgeMachine.computableInPolyTime (D := D))
  have hs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hp)
    (seedComputableInPolyTime (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hs)
    (LinkedDomainPropagationMachine.computableInPolyTime (D := D))

theorem component_of_represents (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (root : Fin n) (a : D) (ha : a∈P.domains root) :
    component (raw,(root.val,a))=List.ofFn
      (CSP.ValueComponentPropagation.reachableSets P.valueEdges (CSP.ScopedInstance.componentSeed root a)) := by
  rw [component,PartitionEdgeMachine.edges_valueEdges P hP raw hraw,hraw.2.1,seed_ofFn P.domains root a ha]
  exact LinkedDomainPropagationMachine.stabilize_ofFn P.valueEdges _

theorem mem_component (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (root y : Fin n) (a b : D) (ha : a∈P.domains root) :
    b∈DomainTableMachine.lookup (y.val,component (raw,(root.val,a))) ↔
      P.ValueConnected (root,a) (y,b) := by
  rw [component_of_represents P hP raw hraw root a ha,DomainTableMachine.lookup_ofFn,
    CSP.ValueComponentPropagation.mem_reachableSets]
  exact P.valueEdges_reachable_iff root y a b

end ImpDichotomy.Complexity.LinkedComponentMachine
