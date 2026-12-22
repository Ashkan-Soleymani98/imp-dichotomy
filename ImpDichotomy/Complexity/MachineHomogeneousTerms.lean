import ImpDichotomy.Complexity.MachineHomogeneousMetadata

/-! # Actual monomial/scaling/accumulator blocks for explicit input terms -/

namespace ImpDichotomy.Complexity.HomogeneousTermMachine

open Turing Computability MachineComposition Reduction.Homogeneous

abbrev metadataEncoding := HomogeneousMetadataMachine.encoding
def entryEncoding := ProductMachine.encoding UnboundedParserMachine.termEncoding
  (ProductMachine.encoding finEncodingNatBool metadataEncoding)

variable {D : Type} [Fintype D]

noncomputable def entry (Γ : Language D) (d : ℕ)
    (data : BinaryInput.Unbounded.TermData × (ℕ × HomogeneousMetadataMachine.Data)) : List BinaryInput.Unbounded.ConstraintData :=
  let t:=data.1
  let i:=data.2.1
  let info:=data.2.2
  let mono:=info.1+i
  let before:=info.2.1+2*i
  let scaled:=before+1
  let after:=before+2
  let fresh:=info.2.2.1+(2*i+1)*info.2.2.2
  let source:=if t.2.length=0 then 1 else mono
  HomogeneousTableMachine.monomial Γ d ((HomogeneousMonomialMachine.describe d t.2),mono) ++
    HomogeneousTableMachine.additions Γ d (HomogeneousScalingMachine.coefficientWrite (t.1,(0,source,scaled,fresh))).2.2 ++
    [HomogeneousTableMachine.addition Γ d (before,scaled,after)]

noncomputable def entryComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime entryEncoding UnboundedParserMachine.constraintListEncoding (entry Γ d) := by
  let et:=UnboundedParserMachine.termEncoding
  let eim:=ProductMachine.encoding finEncodingNatBool metadataEncoding
  let em1:=ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  let em2:=ProductMachine.encoding finEncodingNatBool finEncodingNatBool
  have ht:=productFirstTotalComputableInPolyTime et eim
  have him:=productSecondTotalComputableInPolyTime et eim
  have hi:=MachineComposition.comp him (productFirstTotalComputableInPolyTime finEncodingNatBool metadataEncoding)
  have hm:=MachineComposition.comp him (productSecondTotalComputableInPolyTime finEncodingNatBool metadataEncoding)
  have hc:=MachineComposition.comp ht (productFirstTotalComputableInPolyTime RawFractionMachine.encoding UnboundedParserMachine.natListEncoding)
  have hfac:=MachineComposition.comp ht (productSecondTotalComputableInPolyTime RawFractionMachine.encoding UnboundedParserMachine.natListEncoding)
  have hmonoBase:=MachineComposition.comp hm (productFirstTotalComputableInPolyTime finEncodingNatBool em1)
  have hrest:=MachineComposition.comp hm (productSecondTotalComputableInPolyTime finEncodingNatBool em1)
  have hgateBase:=MachineComposition.comp hrest (productFirstTotalComputableInPolyTime finEncodingNatBool em2)
  have hac:=MachineComposition.comp hrest (productSecondTotalComputableInPolyTime finEncodingNatBool em2)
  have hauxBase:=MachineComposition.comp hac (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hcapacity:=MachineComposition.comp hac (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hzero:=constantEncodedComputableInPolyTime entryEncoding finEncodingNatBool 0
  have hone:=constantEncodedComputableInPolyTime entryEncoding finEncodingNatBool 1
  have htwo:=constantEncodedComputableInPolyTime entryEncoding finEncodingNatBool 2
  have hmono:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmonoBase hi) NatDivisionMachine.addComputableInPolyTime
  have h2i:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hi) NatDivisionMachine.mulComputableInPolyTime
  have hbefore:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hgateBase h2i) NatDivisionMachine.addComputableInPolyTime
  have hscaled:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hbefore hone) NatDivisionMachine.addComputableInPolyTime
  have hafter:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hbefore htwo) NatDivisionMachine.addComputableInPolyTime
  have hi1:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator h2i hone) NatDivisionMachine.addComputableInPolyTime
  have hoff:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi1 hcapacity) NatDivisionMachine.mulComputableInPolyTime
  have hfresh:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hauxBase hoff) NatDivisionMachine.addComputableInPolyTime
  have hlen:=MachineComposition.comp hfac (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hconstant:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlen hzero) natEqualityComputableInPolyTime
  have hsource:=ConditionalMachine.branchComputableInPolyTime entryEncoding finEncodingNatBool .separator hconstant hone hmono
  have hnames:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hzero
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hsource
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hscaled hfresh))
  have hscale:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hnames)
    HomogeneousScalingMachine.coefficientComputableInPolyTime
  have hscaleBody:=MachineComposition.comp hscale
    (productSecondTotalComputableInPolyTime finEncodingBoolBool
      (ProductMachine.encoding finEncodingNatBool HomogeneousAdditionChainMachine.rowsEncoding))
  have hscaleRows:=MachineComposition.comp hscaleBody
    (productSecondTotalComputableInPolyTime finEncodingNatBool HomogeneousAdditionChainMachine.rowsEncoding)
  have hscaleConstraints:=MachineComposition.comp hscaleRows (HomogeneousTableMachine.additionsComputableInPolyTime Γ d)
  have hdesc:=MachineComposition.comp hfac (HomogeneousMonomialMachine.computableInPolyTime d)
  have hmonos:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdesc hmono)
    (HomogeneousTableMachine.monomialComputableInPolyTime Γ d)
  have hsumRow:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hbefore
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hscaled hafter)
  have hsum:=MachineComposition.comp (MachineComposition.comp hsumRow (HomogeneousTableMachine.additionComputableInPolyTime Γ d))
    (FoldMachine.singletonComputableInPolyTime UnboundedParserMachine.constraintEncoding)
  have hprefix:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmonos hscaleConstraints)
    (FoldMachine.appendComputableInPolyTime UnboundedParserMachine.constraintEncoding)
  have hout:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hprefix hsum)
    (FoldMachine.appendComputableInPolyTime UnboundedParserMachine.constraintEncoding)
  simpa only [Function.comp_def,entry,decide_eq_true_eq] using hout

noncomputable def write (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) : List BinaryInput.Unbounded.ConstraintData :=
  (IndexedContextMapMachine.mapFrom (entry Γ d) (HomogeneousMetadataMachine.metadata raw) 0 raw.2.2).flatten

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding UnboundedParserMachine.constraintListEncoding (write Γ d) := by
  have ht:=MachineComposition.comp
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding))
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
  have hm:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht HomogeneousMetadataMachine.computableInPolyTime)
    (IndexedContextMapMachine.computableInPolyTime UnboundedParserMachine.termEncoding UnboundedParserMachine.constraintListEncoding
      metadataEncoding (entry Γ d) (entryComputableInPolyTime Γ d))
  exact MachineComposition.comp hm (ListFlattenMachine.computableInPolyTime UnboundedParserMachine.constraintEncoding)

end ImpDichotomy.Complexity.HomogeneousTermMachine
