import ImpDichotomy.Complexity.PartitionPropagationCorrectness
import ImpDichotomy.Complexity.MachineIrreducibilityRoots

/-! # Actual root initialization and propagated labelled states -/

namespace ImpDichotomy.Complexity.RootPartitionMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}

def entryEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
  (ProductMachine.encoding finEncodingNatBool (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)))

def entry (data : Finset D × (ℕ × IrreducibilityRootMachine.Root (D := D) (k := k))) :
    Option (FinitePartitionMachine.Code D k) :=
  if data.2.1=data.2.2.1 then some data.2.2.2 else none

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D) (k := k)) (PartitionUpdateMachine.elementEncoding (D := D) (k := k)) entry := by
  have ht := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (ProductMachine.encoding finEncodingNatBool (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)))
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)))
  have hr := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)))
  have hx := MachineComposition.comp hr (productFirstTotalComputableInPolyTime finEncodingNatBool (FinitePartitionMachine.encoding (D := D) (k := k)))
  have hcode := MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingNatBool (FinitePartitionMachine.encoding (D := D) (k := k)))
  have hsome := MachineComposition.comp hcode (finiteInputFunctionComputableInPolyTime
    (PartitionUpdateMachine.elementEncoding (D := D) (k := k)) none (fun F : FinitePartitionMachine.Code D k => some F))
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hx) natEqualityComputableInPolyTime
  simpa only [Function.comp_def,entry,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime (entryEncoding (D := D) (k := k)) (PartitionUpdateMachine.elementEncoding (D := D) (k := k)) .separator heq hsome
      (constantEncodedComputableInPolyTime (entryEncoding (D := D) (k := k)) (PartitionUpdateMachine.elementEncoding (D := D) (k := k)) none)

def seed (data : List (Finset D) × IrreducibilityRootMachine.Root (D := D) (k := k)) : PartitionUpdateMachine.State (D := D) (k := k) :=
  IndexedContextMapMachine.mapFrom entry data.2 0 data.1

noncomputable def seedComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)))
      (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) seed :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (PartitionUpdateMachine.elementEncoding (D := D) (k := k)) (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) entry entryComputableInPolyTime

def encoding := ProductMachine.encoding (IrreducibilityRootMachine.rootEncoding (D := D) (k := k))
  (ProductMachine.encoding (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D)))

def propagate (data : IrreducibilityRootMachine.Root (D := D) (k := k) ×
    (List (PartitionUpdateMachine.Edge (D := D)) × List (Finset D))) : PartitionUpdateMachine.State (D := D) (k := k) × ℕ :=
  PartitionPropagationMachine.stabilize (data.2.1,seed (data.2.2,data.1))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D) (k := k)) (PartitionPropagationMachine.resultEncoding (D := D) (k := k)) propagate := by
  have hr := productFirstTotalComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k))
    (ProductMachine.encoding (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k))
    (ProductMachine.encoding (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have he := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hd := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (PartitionPropagationMachine.edgesEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hr) seedComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hs)
    (PartitionPropagationMachine.computableInPolyTime (D := D) (k := k))

theorem seed_canonical {n t : ℕ} {domains : CSP.Domains (Fin n) D} (root : Fin n)
    (F : CSP.FinitePartition (domains root) t) (htk : t≤k) :
    seed (List.ofFn domains,(root.val,FinitePartitionMachine.pad F htk))=
      PartitionUpdateMachine.eraseState (CSP.rootPartitionState root F) htk := by
  rw [seed,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext x
  by_cases hx : x=root
  · subst x
    simp only [entry,Nat.zero_add,if_true,CSP.rootPartitionState_root,Option.map_some]
  · have hv : x.val≠root.val := fun he => hx (Fin.ext he)
    have hroot : CSP.rootPartitionState root F x=none := by rw [CSP.rootPartitionState,dif_neg hx]
    simp only [entry,Nat.zero_add,hv,if_false,hroot,Option.map_none]

theorem propagate_canonical {n t : ℕ} {domains : CSP.Domains (Fin n) D}
    (edges : List (CSP.PartitionEdge domains)) (root : Fin n) (F : CSP.FinitePartition (domains root) t) (htk : t≤k) :
    propagate ((root.val,FinitePartitionMachine.pad F htk),(edges.map PartitionUpdateMachine.eraseEdge,List.ofFn domains))=
      (PartitionUpdateMachine.eraseState (CSP.stabilizePartitions edges (CSP.rootPartitionState root F)).state htk,
        (CSP.stabilizePartitions edges (CSP.rootPartitionState root F)).additions) := by
  rw [propagate,seed_canonical,PartitionPropagationMachine.stabilize_canonical]

end ImpDichotomy.Complexity.RootPartitionMachine
