import ImpDichotomy.Complexity.MachineLinearKernelCodes
import ImpDichotomy.Complexity.MachineScopedProjection
import ImpDichotomy.Complexity.MachineScopedInstanceProjection

/-! # Actual linear-kernel quotient domains and constraint image tables

All supplied rows are checked against the current domains and repeated
coordinates before mapping. Current subsets, kernel classes and quotient
domains are fixed finite letters; variable labels, scopes, row lists and
constraint lists remain stack data and are traversed by actual machines.
-/

namespace ImpDichotomy.Complexity.LinearQuotientMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Context := List ℕ × List (Finset D)
abbrev contextEncoding := ScopedProjectionMachine.tupleContextEncoding (D := D)
def entryEncoding := ProductMachine.encoding (singletonEncoding D) (ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D)))

noncomputable def entry (w : (Fin m → D) → D) (data : D × (ℕ × Context (D := D))) : Finset D :=
  LinearKernelCodeMachine.block w (DomainTableMachine.lookup (data.2.2.1[data.2.1]?.getD 0,data.2.2.2)) data.1

noncomputable def entryComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (singletonEncoding (Finset D)) (entry w) := by
  let ec := ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D))
  have hv := productFirstTotalComputableInPolyTime (singletonEncoding D) ec
  have ht := productSecondTotalComputableInPolyTime (singletonEncoding D) ec
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D)))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D)))
  have hd := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (DomainTableMachine.encoding (D := D)))
  have hl := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hi)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  have hx := MachineComposition.comp hl (optionGetDComputableInPolyTime finEncodingNatBool 0)
  have hdomain := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd)
    (DomainTableMachine.lookupComputableInPolyTime (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdomain hv)
    (LinearKernelCodeMachine.blockComputableInPolyTime w)

noncomputable def row (w : (Fin m → D) → D) (data : List D × Context (D := D)) : List (Finset D) :=
  IndexedContextMapMachine.mapFrom (entry w) data.2 0 data.1

noncomputable def rowComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (ProductMachine.encoding (ScopedTableMachine.tupleEncoding (D := D)) (contextEncoding (D := D)))
      (ScopedTableMachine.tupleEncoding (D := Finset D)) (row w) :=
  IndexedContextMapMachine.computableInPolyTime (singletonEncoding D) (singletonEncoding (Finset D))
    (contextEncoding (D := D)) (entry w) (entryComputableInPolyTime w)

def constraintInputEncoding := ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))

noncomputable def rows (w : (Fin m → D) → D)
    (data : ScopedTableMachine.ConstraintData (D := D) × List (Finset D)) : List (List (Finset D)) :=
  (data.1.2.filter (fun a => ScopedProjectionMachine.admissible (a,(data.1.1,data.2)))).map
    (fun a => row w (a,(data.1.1,data.2)))

noncomputable def rowsComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (constraintInputEncoding (D := D)) (ScopedTableMachine.tableEncoding (D := Finset D)) (rows w) := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hd := productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have ht := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hd
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hctx)
    (ContextFilterMachine.computableInPolyTime (ScopedTableMachine.tupleEncoding (D := D)) (contextEncoding (D := D))
      ScopedProjectionMachine.admissible (ScopedProjectionMachine.admissibleComputableInPolyTime (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hctx)
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D))
      (ScopedTableMachine.tupleEncoding (D := Finset D)) (contextEncoding (D := D)) (row w) (rowComputableInPolyTime w))

noncomputable def constraint (w : (Fin m → D) → D)
    (data : ScopedTableMachine.ConstraintData (D := D) × List (Finset D)) : ScopedTableMachine.ConstraintData (D := Finset D) :=
  (data.1.1,rows w data)

noncomputable def constraintComputableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (constraintInputEncoding (D := D)) (ScopedTableMachine.constraintEncoding (D := Finset D)) (constraint w) := by
  have hs := MachineComposition.comp
    (productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
    (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hs (rowsComputableInPolyTime w)

noncomputable def quotient (w : (Fin m → D) → D) (raw : ScopedInstanceMachine.Data (D := D)) : ScopedInstanceMachine.Data (D := Finset D) :=
  (raw.1,(raw.2.1.map (LinearKernelCodeMachine.quotientDomain w),raw.2.2.map (fun c => constraint w (c,raw.2.1))))

noncomputable def computableInPolyTime (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := Finset D)) (quotient w) := by
  have hv := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hdomains := MachineComposition.comp hd (encodedListMapComputableInPolyTime
    (DomainTableMachine.elementEncoding (D := D)) (DomainTableMachine.elementEncoding (D := Finset D))
    (LinearKernelCodeMachine.quotientDomain w) (LinearKernelCodeMachine.quotientDomainComputableInPolyTime w))
  have hconstraints := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd)
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
      (ScopedTableMachine.constraintEncoding (D := Finset D)) (DomainTableMachine.encoding (D := D))
      (constraint w) (constraintComputableInPolyTime w))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdomains hconstraints)

end ImpDichotomy.Complexity.LinearQuotientMachine
