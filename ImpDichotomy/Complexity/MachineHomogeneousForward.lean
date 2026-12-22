import ImpDichotomy.Complexity.MachineHomogeneousTerms
import ImpDichotomy.Complexity.MachineUnboundedEncoder

/-! # The actual raw forward writer for Supplement E

This module constructs the entire numbered target and its binary word on
all raw arrays. Its operational certificate has no source-validity or time
premise. Correctness on represented bounded inputs, and the external
malformed-source guard, are separate semantic wrappers.
-/

namespace ImpDichotomy.Complexity.HomogeneousForwardMachine

open Turing Computability MachineComposition Reduction.Homogeneous

variable {D : Type} [Fintype D]

abbrev inputEncoding := UnboundedParserMachine.inputEncoding
abbrev constraintsEncoding := UnboundedParserMachine.constraintListEncoding

noncomputable def initial (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) : List BinaryInput.Unbounded.ConstraintData :=
  let info:=HomogeneousMetadataMachine.metadata raw
  HomogeneousTableMachine.additions Γ d
    (HomogeneousScalingMachine.coefficientWrite (RationalCoefficient.rawZero,(0,1,info.2.1,info.2.2.1))).2.2

noncomputable def initialComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime inputEncoding constraintsEncoding (initial Γ d) := by
  let em:=HomogeneousMetadataMachine.encoding
  let em1:=ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  let em2:=ProductMachine.encoding finEncodingNatBool finEncodingNatBool
  have hm:=HomogeneousMetadataMachine.computableInPolyTime
  have hr:=MachineComposition.comp hm (productSecondTotalComputableInPolyTime finEncodingNatBool em1)
  have hg:=MachineComposition.comp hr (productFirstTotalComputableInPolyTime finEncodingNatBool em2)
  have hac:=MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingNatBool em2)
  have ha:=MachineComposition.comp hac (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hzero:=constantEncodedComputableInPolyTime inputEncoding finEncodingNatBool 0
  have hone:=constantEncodedComputableInPolyTime inputEncoding finEncodingNatBool 1
  have hc:=constantEncodedComputableInPolyTime inputEncoding RawFractionMachine.encoding RationalCoefficient.rawZero
  have hn:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hzero
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hone (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg ha))
  have hs:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hn)
    HomogeneousScalingMachine.coefficientComputableInPolyTime
  have hb:=MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool HomogeneousAdditionChainMachine.rowsEncoding))
  have hrows:=MachineComposition.comp hb (productSecondTotalComputableInPolyTime finEncodingNatBool HomogeneousAdditionChainMachine.rowsEncoding)
  have h:=MachineComposition.comp hrows (HomogeneousTableMachine.additionsComputableInPolyTime Γ d)
  simpa only [Function.comp_def,initial] using h

noncomputable def final (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) : List BinaryInput.Unbounded.ConstraintData :=
  [HomogeneousTableMachine.nonzero Γ d ((HomogeneousMetadataMachine.metadata raw).2.1+2*raw.2.2.length)]

noncomputable def finalComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime inputEncoding constraintsEncoding (final Γ d) := by
  let em1:=ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  let em2:=ProductMachine.encoding finEncodingNatBool finEncodingNatBool
  have hrest:=MachineComposition.comp HomogeneousMetadataMachine.computableInPolyTime
    (productSecondTotalComputableInPolyTime finEncodingNatBool em1)
  have hg:=MachineComposition.comp hrest (productFirstTotalComputableInPolyTime finEncodingNatBool em2)
  have ht:=MachineComposition.comp
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
      (ProductMachine.encoding constraintsEncoding UnboundedParserMachine.termListEncoding))
    (productSecondTotalComputableInPolyTime constraintsEncoding UnboundedParserMachine.termListEncoding)
  have hL:=MachineComposition.comp ht (ListLengthMachine.computableInPolyTime UnboundedParserMachine.termEncoding)
  have htwo:=constantEncodedComputableInPolyTime inputEncoding finEncodingNatBool 2
  have h2L:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hL) NatDivisionMachine.mulComputableInPolyTime
  have hout:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg h2L) NatDivisionMachine.addComputableInPolyTime
  have hc:=MachineComposition.comp hout (HomogeneousTableMachine.nonzeroComputableInPolyTime Γ d)
  have h:=MachineComposition.comp hc (FoldMachine.singletonComputableInPolyTime UnboundedParserMachine.constraintEncoding)
  simpa only [Function.comp_def,final] using h

noncomputable def constraints (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) : List BinaryInput.Unbounded.ConstraintData :=
  HomogeneousMetadataMachine.domains Γ d raw.1 ++
    raw.2.1.map (HomogeneousTableMachine.original Γ d) ++ initial Γ d raw ++ HomogeneousTermMachine.write Γ d raw ++ final Γ d raw

private noncomputable def appendPrograms {A : Type} (ea : FinEncoding A) (blank : ea.Γ) {f g : A → List BinaryInput.Unbounded.ConstraintData}
    (hf : TM2ComputableInPolyTime ea constraintsEncoding f) (hg : TM2ComputableInPolyTime ea constraintsEncoding g) :
    TM2ComputableInPolyTime ea constraintsEncoding (fun a => f a++g a) :=
  MachineComposition.comp (fanoutComputableInPolyTime blank hf hg) (FoldMachine.appendComputableInPolyTime UnboundedParserMachine.constraintEncoding)

noncomputable def constraintsComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime inputEncoding constraintsEncoding (constraints Γ d) := by
  have hd:=productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding constraintsEncoding UnboundedParserMachine.termListEncoding)
  have hdomains:=MachineComposition.comp hd (HomogeneousMetadataMachine.domainsComputableInPolyTime Γ d)
  have hrest:=productSecondTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding constraintsEncoding UnboundedParserMachine.termListEncoding)
  have hc:=MachineComposition.comp hrest (productFirstTotalComputableInPolyTime constraintsEncoding UnboundedParserMachine.termListEncoding)
  have horiginal:=MachineComposition.comp hc (encodedListMapComputableInPolyTime UnboundedParserMachine.constraintEncoding
    UnboundedParserMachine.constraintEncoding (HomogeneousTableMachine.original Γ d) (HomogeneousTableMachine.originalComputableInPolyTime Γ d))
  exact appendPrograms inputEncoding .separator
    (appendPrograms inputEncoding .separator
      (appendPrograms inputEncoding .separator (appendPrograms inputEncoding .separator hdomains horiginal) (initialComputableInPolyTime Γ d))
      (HomogeneousTermMachine.computableInPolyTime Γ d)) (finalComputableInPolyTime Γ d)

noncomputable def write (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) : BinaryInput.Unbounded.InputData :=
  (HomogeneousDeclarationMachine.declarations raw,(constraints Γ d raw,[]))

noncomputable def computableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime inputEncoding inputEncoding (write Γ d) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator HomogeneousDeclarationMachine.computableInPolyTime
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator (constraintsComputableInPolyTime Γ d)
      (constantEncodedComputableInPolyTime inputEncoding UnboundedParserMachine.termListEncoding []))

noncomputable def binary (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode (write Γ d raw)

noncomputable def binaryComputableInPolyTime (Γ : Language D) (d : ℕ) :
    TM2ComputableInPolyTime inputEncoding bitsEncoding (binary Γ d) :=
  MachineComposition.comp (computableInPolyTime Γ d) UnboundedEncoderMachine.computableInPolyTime

theorem binary_decode (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) :
    BinaryInput.Unbounded.inputCodec.decode (binary Γ d raw)=some (write Γ d raw) :=
  BinaryInput.Unbounded.inputCodec.decode_encode _

theorem query_empty (Γ : Language D) (d : ℕ) (raw : BinaryInput.Unbounded.InputData) : (write Γ d raw).2.2=[] := rfl

end ImpDichotomy.Complexity.HomogeneousForwardMachine
