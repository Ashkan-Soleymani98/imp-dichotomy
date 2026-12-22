import ImpDichotomy.Complexity.MachineScopedDomainRestore

/-! # Actual single-domain updates on ambient scoped representations -/

namespace ImpDichotomy.Complexity.ScopedDomainUpdateMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Update := ℕ × Finset D
def updateEncoding := ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D))
def contextEncoding := ProductMachine.encoding finEncodingNatBool (updateEncoding (D := D))
def entryEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) (contextEncoding (D := D))

def entry (data : Finset D × (ℕ × Update (D := D))) : Finset D :=
  if data.2.1=data.2.2.1 then data.2.2.2 else data.1

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) entry := by
  have hold := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) (contextEncoding (D := D))
  have ht := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) (contextEncoding (D := D))
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (updateEncoding (D := D)))
  have hu := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (updateEncoding (D := D)))
  have hx := MachineComposition.comp hu (productFirstTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hv := MachineComposition.comp hu (productSecondTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hx) natEqualityComputableInPolyTime
  simpa only [entry,Function.comp_def,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime (entryEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) .separator heq hv hold

def domains (data : List (Finset D) × Update (D := D)) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom entry data.2 0 data.1

noncomputable def domainsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (updateEncoding (D := D)))
      (DomainTableMachine.encoding (D := D)) domains :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (DomainTableMachine.elementEncoding (D := D)) (updateEncoding (D := D)) entry entryComputableInPolyTime

def encoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (updateEncoding (D := D))

def update (data : ScopedInstanceMachine.Data (D := D) × Update (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  (data.1.1,(domains (data.1.2.1,data.2),data.1.2.2))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) update := by
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (updateEncoding (D := D))
  have hu := productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (updateEncoding (D := D))
  have hv := MachineComposition.comp hr (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hout := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hu) domainsComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hout hc)

end ImpDichotomy.Complexity.ScopedDomainUpdateMachine
