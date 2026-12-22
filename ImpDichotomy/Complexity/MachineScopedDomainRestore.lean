import ImpDichotomy.Complexity.MachineScopedPalette

/-! # Actual restoration of active-numbered domains to ambient scoped slots

Only active labels are replaced. Inactive ambient slots retain their exact
original subset letter. Both lists and binary indices remain stack data, and
all lookups are total on malformed arrays.
-/

namespace ImpDichotomy.Complexity.ScopedDomainRestoreMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Context := List ℕ × List (Finset D)
def contextEncoding := ProductMachine.encoding FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D))
def indexedContextEncoding := ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D))
def entryEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D)) (indexedContextEncoding (D := D))

def found (data : Finset D × (ℕ × Context (D := D))) : Bool × ℕ := ListIndexOfMachine.indexOf (data.2.2.1,data.2.1)

def entry (data : Finset D × (ℕ × Context (D := D))) : Finset D :=
  if (found data).1 then DomainTableMachine.lookup ((found data).2,data.2.2.2) else data.1

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) entry := by
  have hold := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) (indexedContextEncoding (D := D))
  have ht := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D)) (indexedContextEncoding (D := D))
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D)))
  have hvars := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D)))
  have hnew := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D)))
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hvars hi) ListIndexOfMachine.natComputableInPolyTime
  have hflag := MachineComposition.comp hf (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hnum := MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hvalue := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnum hnew)
    (DomainTableMachine.lookupComputableInPolyTime (D := D))
  exact ConditionalMachine.branchComputableInPolyTime (entryEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) .separator
    hflag hvalue hold

def domains (data : List (Finset D) × Context (D := D)) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom entry data.2 0 data.1

noncomputable def domainsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (contextEncoding (D := D)))
      (DomainTableMachine.encoding (D := D)) domains :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (DomainTableMachine.elementEncoding (D := D)) (contextEncoding (D := D)) entry entryComputableInPolyTime

def encoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D))

def restore (data : ScopedInstanceMachine.Data (D := D) × List (Finset D)) : ScopedInstanceMachine.Data (D := D) :=
  (data.1.1,(domains (data.1.2.1,(ScopedPaletteMachine.activeIndices data.1,data.2)),data.1.2.2))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) restore := by
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hn := productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hv := MachineComposition.comp hr (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hactive := MachineComposition.comp hr (ScopedPaletteMachine.activeIndicesComputableInPolyTime (D := D))
  have hout := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hactive hn)) domainsComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hout hc)

end ImpDichotomy.Complexity.ScopedDomainRestoreMachine
