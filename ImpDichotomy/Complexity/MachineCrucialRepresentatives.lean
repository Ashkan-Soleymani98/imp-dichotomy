import ImpDichotomy.Complexity.MachineMaximalCrucialQuery
import ImpDichotomy.Complexity.MachineListTake

/-!
# Actual first-minimal representative extraction

One enabled minimal row is retained per mutual-weakening class. Earlier
positions are scanned using binary index comparisons, with no value-sized
allocation. This removes redundant pool clauses before using a literal
crucial constraint family; the entire upward pool remains available as the
separate proof and trial representation.
-/

namespace ImpDichotomy.Complexity.CrucialRepresentativeMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Context := CrucialMaskMachine.State (D := D)×List (Finset D)
def encoding := ProductMachine.encoding (CrucialMaskMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D))
def testEncoding := ProductMachine.encoding (CrucialMaskMachine.elementEncoding (D := D))
  (ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D)))

def equivalentEnabled (input : CrucialMaskMachine.Tagged (D := D)×(CrucialMaskMachine.Clause (D := D)×List (Finset D))) : Bool :=
  input.1.1 && ScopedWeakeningMachine.equivalent (input.1.2,input.2)

noncomputable def equivalentEnabledComputableInPolyTime :
    TM2ComputableInPolyTime (testEncoding (D := D)) finEncodingBoolBool equivalentEnabled := by
  let ec := ScopedTableMachine.constraintEncoding (D := D)
  let ed := DomainTableMachine.encoding (D := D)
  let er := ProductMachine.encoding ec ed
  have hr := productFirstTotalComputableInPolyTime (CrucialMaskMachine.elementEncoding (D := D)) er
  have hflag := MachineComposition.comp hr (productFirstTotalComputableInPolyTime finEncodingBoolBool ec)
  have hrow := MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingBoolBool ec)
  have hctx := productSecondTotalComputableInPolyTime (CrucialMaskMachine.elementEncoding (D := D)) er
  have hequiv := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrow hctx)
    ScopedWeakeningMachine.equivalentComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hflag hequiv)
    BooleanListMachine.andComputableInPolyTime

def entryEncoding := ProductMachine.encoding (CrucialMaskMachine.elementEncoding (D := D))
  (ProductMachine.encoding finEncodingNatBool (encoding (D := D)))

def entry (input : CrucialMaskMachine.Tagged (D := D)×(ℕ×Context (D := D))) : CrucialMaskMachine.Tagged (D := D) :=
  (input.1.1 && CrucialMaskMachine.minimal (input.2.2.1,(input.1.2,input.2.2.2)) &&
    !(input.2.2.1.take input.2.1).any (fun other=>equivalentEnabled (other,(input.1.2,input.2.2.2))),input.1.2)

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (CrucialMaskMachine.elementEncoding (D := D)) entry := by
  let et := CrucialMaskMachine.elementEncoding (D := D)
  let ec := ScopedTableMachine.constraintEncoding (D := D)
  let ed := DomainTableMachine.encoding (D := D)
  let em := CrucialMaskMachine.encoding (D := D)
  let ei := ProductMachine.encoding finEncodingNatBool (encoding (D := D))
  have hrow := productFirstTotalComputableInPolyTime et ei
  have hflag := MachineComposition.comp hrow (productFirstTotalComputableInPolyTime finEncodingBoolBool ec)
  have hclause := MachineComposition.comp hrow (productSecondTotalComputableInPolyTime finEncodingBoolBool ec)
  have htail := productSecondTotalComputableInPolyTime et ei
  have hindex := MachineComposition.comp htail (productFirstTotalComputableInPolyTime finEncodingNatBool (encoding (D := D)))
  have hctx := MachineComposition.comp htail (productSecondTotalComputableInPolyTime finEncodingNatBool (encoding (D := D)))
  have hstate := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime em ed)
  have hdomains := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime em ed)
  have hselected := fanoutComputableInPolyTime ProductMachine.Symbol.separator hclause hdomains
  have hminimal := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hstate hselected)
    CrucialMaskMachine.minimalComputableInPolyTime
  have hprefix := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hstate hindex)
    (ListTakeMachine.computableInPolyTime et)
  have hearlier := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hprefix hselected)
    (ContextBooleanScanMachine.anyComputableInPolyTime et (ProductMachine.encoding ec ed)
      equivalentEnabled equivalentEnabledComputableInPolyTime)
  have hfirst := MachineComposition.comp hearlier booleanNotComputableInPolyTime
  have hboth := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hflag hminimal)
    BooleanListMachine.andComputableInPolyTime
  have hkeep := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hboth hfirst)
    BooleanListMachine.andComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hkeep hclause

def mask (input : Context (D := D)) : CrucialMaskMachine.State (D := D) :=
  IndexedContextMapMachine.mapFrom entry input 0 input.1

noncomputable def maskComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (CrucialMaskMachine.encoding (D := D)) mask := by
  have hs := productFirstTotalComputableInPolyTime (CrucialMaskMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs (idComputableInPolyTime (encoding (D := D))))
    (IndexedContextMapMachine.computableInPolyTime (CrucialMaskMachine.elementEncoding (D := D))
      (CrucialMaskMachine.elementEncoding (D := D)) (encoding (D := D)) entry entryComputableInPolyTime)

def rows (input : Context (D := D)) : List (CrucialMaskMachine.Clause (D := D)) := CrucialMaskMachine.rows (mask input)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)) rows :=
  MachineComposition.comp maskComputableInPolyTime CrucialMaskMachine.rowsComputableInPolyTime

end ImpDichotomy.Complexity.CrucialRepresentativeMachine
