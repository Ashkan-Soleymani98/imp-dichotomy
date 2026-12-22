import ImpDichotomy.Complexity.CrucialMaskProgress
import ImpDichotomy.Complexity.MachineCrucialFibreCoverage

/-!
# One actual maximal-weakening round with a fixed reference and probe list

Every trial disables a displayed enabled index and its mutual weakening
class. The candidate is accepted only if it is minimal and the literal
class-fibre probes do not all succeed. The first accepted candidate is
returned. Variable fallback state and every candidate payload stay on
stacks, and all recursive calls use the actual supplied TM2 program.
-/

namespace ImpDichotomy.Complexity.CrucialRoundMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Reference := List (CrucialFibreCoverageMachine.Probe (D := D))×ScopedInstanceMachine.Data (D := D)
def referenceEncoding := ProductMachine.encoding (CrucialFibreCoverageMachine.probesEncoding (D := D))
  (ScopedInstanceMachine.encoding (D := D))
abbrev Input := Reference (D := D)×CrucialMaskMachine.State (D := D)
def encoding := ProductMachine.encoding (referenceEncoding (D := D)) (CrucialMaskMachine.encoding (D := D))
abbrev Result := Bool×CrucialMaskMachine.State (D := D)
def resultEncoding := ProductMachine.encoding finEncodingBoolBool (CrucialMaskMachine.encoding (D := D))
def candidateEncoding := ProductMachine.encoding (CrucialMaskMachine.elementEncoding (D := D))
  (ProductMachine.encoding finEncodingNatBool (encoding (D := D)))

def trial (input : CrucialMaskMachine.Tagged (D := D)×(ℕ×Input (D := D))) : CrucialMaskMachine.State (D := D) :=
  CrucialMaskMachine.remove (input.2.2.2,((input.2.1,input.1.2),input.2.2.1.2.2.1))

def candidate (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : CrucialMaskMachine.Tagged (D := D)×(ℕ×Input (D := D))) : Result (D := D) :=
  (input.1.1 && CrucialMaskMachine.minimal (input.2.2.2,(input.1.2,input.2.2.1.2.2.1)) &&
    !CrucialFibreCoverageMachine.full solve (input.2.2.1.1,CrucialMaskMachine.query (input.2.2.1.2,trial input)),trial input)

noncomputable def candidateComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (candidateEncoding (D := D)) (resultEncoding (D := D)) (candidate solve) := by
  let et := CrucialMaskMachine.elementEncoding (D := D)
  let es := CrucialMaskMachine.encoding (D := D)
  let er := referenceEncoding (D := D)
  let ec := ScopedTableMachine.constraintEncoding (D := D)
  let ed := DomainTableMachine.encoding (D := D)
  let ei := encoding (D := D)
  let en := ProductMachine.encoding finEncodingNatBool ei
  have hrow := productFirstTotalComputableInPolyTime et en
  have htail := productSecondTotalComputableInPolyTime et en
  have hindex := MachineComposition.comp htail (productFirstTotalComputableInPolyTime finEncodingNatBool ei)
  have hinput := MachineComposition.comp htail (productSecondTotalComputableInPolyTime finEncodingNatBool ei)
  have hreference := MachineComposition.comp hinput (productFirstTotalComputableInPolyTime er es)
  have hstate := MachineComposition.comp hinput (productSecondTotalComputableInPolyTime er es)
  have hprobes := MachineComposition.comp hreference (productFirstTotalComputableInPolyTime
    (CrucialFibreCoverageMachine.probesEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))
  have hraw := MachineComposition.comp hreference (productSecondTotalComputableInPolyTime
    (CrucialFibreCoverageMachine.probesEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))
  have hrawTail := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding ed (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hdomains := MachineComposition.comp hrawTail (productFirstTotalComputableInPolyTime ed (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have henabled := MachineComposition.comp hrow (productFirstTotalComputableInPolyTime finEncodingBoolBool ec)
  have hclause := MachineComposition.comp hrow (productSecondTotalComputableInPolyTime finEncodingBoolBool ec)
  have htarget := fanoutComputableInPolyTime ProductMachine.Symbol.separator hindex hclause
  have htrial := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hstate
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator htarget hdomains)) CrucialMaskMachine.removeComputableInPolyTime
  have hminimal := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hstate
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hclause hdomains)) CrucialMaskMachine.minimalComputableInPolyTime
  have hquery := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hraw htrial)
    CrucialMaskMachine.queryComputableInPolyTime
  have hfull := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hprobes hquery)
    (CrucialFibreCoverageMachine.computableInPolyTime solve hsolve)
  have hnfull := MachineComposition.comp hfull booleanNotComputableInPolyTime
  have hminEnabled := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator henabled hminimal)
    BooleanListMachine.andComputableInPolyTime
  have haccept := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hminEnabled hnfull)
    BooleanListMachine.andComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator haccept htrial

def candidates (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) : List (Result (D := D)) :=
  IndexedContextMapMachine.mapFrom (candidate solve) input 0 input.2

noncomputable def candidatesComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) (FoldMachine.listEncoding (resultEncoding (D := D))) (candidates solve) := by
  have hs := productSecondTotalComputableInPolyTime (referenceEncoding (D := D)) (CrucialMaskMachine.encoding (D := D))
  have hi := idComputableInPolyTime (encoding (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hi)
    (IndexedContextMapMachine.computableInPolyTime (CrucialMaskMachine.elementEncoding (D := D))
      (resultEncoding (D := D)) (encoding (D := D)) (candidate solve) (candidateComputableInPolyTime solve hsolve))

def selected (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) : Result (D := D) :=
  (FindFirstMachine.select Prod.fst (false,[]) (candidates solve input)).2

noncomputable def selectedComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) (resultEncoding (D := D)) (selected solve) := by
  have hf := MachineComposition.comp (candidatesComputableInPolyTime solve hsolve)
    (FindFirstMachine.computableInPolyTime (resultEncoding (D := D)) (false,[]) Prod.fst
      (productFirstTotalComputableInPolyTime finEncodingBoolBool (CrucialMaskMachine.encoding (D := D))))
  exact MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool (resultEncoding (D := D)))

def round (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) : Result (D := D) :=
  if (selected solve input).1 then selected solve input else (false,input.2)

noncomputable def computableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) (resultEncoding (D := D)) (round solve) := by
  have hs := selectedComputableInPolyTime solve hsolve
  have hf := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool (CrucialMaskMachine.encoding (D := D)))
  have hstate := productSecondTotalComputableInPolyTime (referenceEncoding (D := D)) (CrucialMaskMachine.encoding (D := D))
  have hn := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime (encoding (D := D)) finEncodingBoolBool false) hstate
  exact ConditionalMachine.branchComputableInPolyTime (encoding (D := D)) (resultEncoding (D := D))
    ProductMachine.Symbol.separator hf hs hn

end ImpDichotomy.Complexity.CrucialRoundMachine
