import ImpDichotomy.Complexity.CrucialRepresentativeCorrectness
import ImpDichotomy.Complexity.CrucialMaximalPoolCorrectness

/-! # Actual named query writer retaining first minimal pool representatives -/

namespace ImpDichotomy.Complexity.CrucialRepresentativeMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

def query (state : CrucialIterationMachine.State (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  (state.1.2.1,(state.1.2.2.1,rows (state.2.2,state.1.2.2.1)))

noncomputable def queryComputableInPolyTime :
    TM2ComputableInPolyTime (CrucialIterationMachine.encoding (D := D))
      (ScopedInstanceMachine.encoding (D := D)) query := by
  let er := CrucialRoundMachine.referenceEncoding (D := D)
  let et := CrucialRoundMachine.resultEncoding (D := D)
  let ep := CrucialFibreCoverageMachine.probesEncoding (D := D)
  let em := CrucialMaskMachine.encoding (D := D)
  let ed := DomainTableMachine.encoding (D := D)
  let ec := PartitionEdgeMachine.constraintsEncoding (D := D)
  let en := FiniteSupportMachine.encoding
  have href := productFirstTotalComputableInPolyTime er et
  have hraw := MachineComposition.comp href (productSecondTotalComputableInPolyTime ep (ScopedInstanceMachine.encoding (D := D)))
  have hnames := MachineComposition.comp hraw (productFirstTotalComputableInPolyTime en (ProductMachine.encoding ed ec))
  have htail := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime en (ProductMachine.encoding ed ec))
  have hdomains := MachineComposition.comp htail (productFirstTotalComputableInPolyTime ed ec)
  have hresult := productSecondTotalComputableInPolyTime er et
  have hmask := MachineComposition.comp hresult (productSecondTotalComputableInPolyTime finEncodingBoolBool em)
  have hrows := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmask hdomains)
    computableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hnames
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdomains hrows)

theorem query_names (state : CrucialIterationMachine.State (D := D)) : (query state).1=state.1.2.1 := rfl
theorem query_domains (state : CrucialIterationMachine.State (D := D)) : (query state).2.1=state.1.2.2.1 := rfl

end ImpDichotomy.Complexity.CrucialRepresentativeMachine
