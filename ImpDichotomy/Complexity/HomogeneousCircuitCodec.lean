import ImpDichotomy.Complexity.MachineHomogeneousCircuitExpansion

/-! # An explicit binary codec for the restricted circuit manifest

Every list/product parser and encoder is a checked finite TM2 program.
The codec stores original declarations/constraints, whole monomial words,
arithmetic coefficients, binary references and the final output reference.
It permits raw data; scope and backward-reference validity are checked by
separate semantic validation, rather than hidden in the decoder.
-/

namespace ImpDichotomy.Complexity.HomogeneousExpansionMachine

open Turing Computability MachineComposition PrefixParserMachine

def indicesCodec : PrefixCodec (ℕ × ℕ) := PrefixCodec.nat.prod PrefixCodec.nat
def payloadCodec : PrefixCodec (RationalCoefficient × (ℕ × ℕ)) := BinaryInput.rationalCodec.prod indicesCodec
def gateCodec : PrefixCodec RawGate := PrefixCodec.nat.prod payloadCodec
def gatesCodec : PrefixCodec (List RawGate) := PrefixCodec.list gateCodec
def catalogueCodec : PrefixCodec HomogeneousCircuitInputMachine.Catalogue := PrefixCodec.list (PrefixCodec.list PrefixCodec.nat)
def instanceCodec : PrefixCodec InstanceData := (PrefixCodec.list PrefixCodec.unit).prod
  (PrefixCodec.list BinaryInput.Unbounded.constraintCodec)
def tailCodec : PrefixCodec (List RawGate × ℕ) := gatesCodec.prod PrefixCodec.nat
def bodyCodec : PrefixCodec (HomogeneousCircuitInputMachine.Catalogue × (List RawGate × ℕ)) := catalogueCodec.prod tailCodec
def codec : PrefixCodec Data := instanceCodec.prod bodyCodec

theorem indicesCodec_exact : indicesCodec.Exact := PrefixCodec.nat_exact.prod PrefixCodec.nat_exact
theorem payloadCodec_exact : payloadCodec.Exact := BinaryInput.rationalCodec_exact.prod indicesCodec_exact
theorem gateCodec_exact : gateCodec.Exact := PrefixCodec.nat_exact.prod payloadCodec_exact
theorem gatesCodec_exact : gatesCodec.Exact := gateCodec_exact.list
theorem catalogueCodec_exact : catalogueCodec.Exact := PrefixCodec.nat_exact.list.list
theorem instanceCodec_exact : instanceCodec.Exact := PrefixCodec.unit_exact.list.prod BinaryInput.Unbounded.constraintCodec_exact.list
theorem tailCodec_exact : tailCodec.Exact := gatesCodec_exact.prod PrefixCodec.nat_exact
theorem bodyCodec_exact : bodyCodec.Exact := catalogueCodec_exact.prod tailCodec_exact
theorem codec_exact : codec.Exact := instanceCodec_exact.prod bodyCodec_exact

noncomputable def indicesParseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding HomogeneousCircuitMachine.indicesEncoding) indicesCodec.parse :=
  ProductParserMachine.computableInPolyTime _ _ _ _ natComputableInPolyTime natComputableInPolyTime
    PrefixCodec.nat_exact PrefixCodec.nat_exact

noncomputable def payloadParseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding HomogeneousCircuitMachine.payloadEncoding) payloadCodec.parse :=
  ProductParserMachine.computableInPolyTime _ _ _ _ coefficientComputableInPolyTime indicesParseComputableInPolyTime
    BinaryInput.rationalCodec_exact indicesCodec_exact

noncomputable def gateParseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding rawGateEncoding) gateCodec.parse :=
  ProductParserMachine.computableInPolyTime _ _ _ _ natComputableInPolyTime payloadParseComputableInPolyTime
    PrefixCodec.nat_exact payloadCodec_exact

noncomputable def gatesParseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding rawGatesEncoding) gatesCodec.parse :=
  ListParserMachine.computableInPolyTime _ _ gateParseComputableInPolyTime gateCodec_exact

noncomputable def catalogueParseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding HomogeneousCircuitInputMachine.catalogueEncoding) catalogueCodec.parse :=
  ListParserMachine.computableInPolyTime _ _ UnboundedParserMachine.natListComputableInPolyTime PrefixCodec.nat_exact.list

noncomputable def instanceParseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding instanceEncoding) instanceCodec.parse :=
  ProductParserMachine.computableInPolyTime _ _ _ _ unitListComputableInPolyTime UnboundedParserMachine.constraintListComputableInPolyTime
    PrefixCodec.unit_exact.list BinaryInput.Unbounded.constraintCodec_exact.list

noncomputable def tailParseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding tailEncoding) tailCodec.parse :=
  ProductParserMachine.computableInPolyTime _ _ _ _ gatesParseComputableInPolyTime natComputableInPolyTime
    gatesCodec_exact PrefixCodec.nat_exact

noncomputable def bodyParseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding bodyEncoding) bodyCodec.parse :=
  ProductParserMachine.computableInPolyTime _ _ _ _ catalogueParseComputableInPolyTime tailParseComputableInPolyTime
    catalogueCodec_exact tailCodec_exact

noncomputable def parseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding encoding) codec.parse :=
  ProductParserMachine.computableInPolyTime _ _ _ _ instanceParseComputableInPolyTime bodyParseComputableInPolyTime
    instanceCodec_exact bodyCodec_exact

noncomputable def decodeComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (ListIndexMachine.optionEncoding encoding) codec.decode :=
  PrefixParserMachine.decodeComputableInPolyTime encoding codec parseComputableInPolyTime

noncomputable def indicesEncodeComputableInPolyTime :
    TM2ComputableInPolyTime HomogeneousCircuitMachine.indicesEncoding bitsEncoding indicesCodec.encode :=
  PrefixEncoderMachine.productComputableInPolyTime _ _ _ _ PrefixEncoderMachine.natComputableInPolyTime PrefixEncoderMachine.natComputableInPolyTime

noncomputable def payloadEncodeComputableInPolyTime :
    TM2ComputableInPolyTime HomogeneousCircuitMachine.payloadEncoding bitsEncoding payloadCodec.encode :=
  PrefixEncoderMachine.productComputableInPolyTime _ _ _ _ PrefixEncoderMachine.coefficientComputableInPolyTime indicesEncodeComputableInPolyTime

noncomputable def gateEncodeComputableInPolyTime :
    TM2ComputableInPolyTime rawGateEncoding bitsEncoding gateCodec.encode :=
  PrefixEncoderMachine.productComputableInPolyTime _ _ _ _ PrefixEncoderMachine.natComputableInPolyTime payloadEncodeComputableInPolyTime

noncomputable def gatesEncodeComputableInPolyTime :
    TM2ComputableInPolyTime rawGatesEncoding bitsEncoding gatesCodec.encode :=
  PrefixEncoderMachine.listComputableInPolyTime _ _ gateEncodeComputableInPolyTime

noncomputable def catalogueEncodeComputableInPolyTime :
    TM2ComputableInPolyTime HomogeneousCircuitInputMachine.catalogueEncoding bitsEncoding catalogueCodec.encode :=
  PrefixEncoderMachine.listComputableInPolyTime _ _ UnboundedEncoderMachine.natListComputableInPolyTime

noncomputable def instanceEncodeComputableInPolyTime :
    TM2ComputableInPolyTime instanceEncoding bitsEncoding instanceCodec.encode :=
  PrefixEncoderMachine.productComputableInPolyTime _ _ _ _ UnboundedEncoderMachine.declarationsComputableInPolyTime
    UnboundedEncoderMachine.constraintListComputableInPolyTime

noncomputable def tailEncodeComputableInPolyTime :
    TM2ComputableInPolyTime tailEncoding bitsEncoding tailCodec.encode :=
  PrefixEncoderMachine.productComputableInPolyTime _ _ _ _ gatesEncodeComputableInPolyTime PrefixEncoderMachine.natComputableInPolyTime

noncomputable def bodyEncodeComputableInPolyTime :
    TM2ComputableInPolyTime bodyEncoding bitsEncoding bodyCodec.encode :=
  PrefixEncoderMachine.productComputableInPolyTime _ _ _ _ catalogueEncodeComputableInPolyTime tailEncodeComputableInPolyTime

noncomputable def encodeComputableInPolyTime :
    TM2ComputableInPolyTime encoding bitsEncoding codec.encode :=
  PrefixEncoderMachine.productComputableInPolyTime _ _ _ _ instanceEncodeComputableInPolyTime bodyEncodeComputableInPolyTime

def defaultData : Data := (([],[]),([],([],1)))

def binaryMap (d : ℕ) (bits : Bits) : Bits := binary d ((codec.decode bits).getD defaultData)

noncomputable def binaryMapComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (binaryMap d) := by
  have h:=MachineComposition.comp decodeComputableInPolyTime (optionGetDComputableInPolyTime encoding defaultData)
  simpa only [Function.comp_def,binaryMap] using MachineComposition.comp h (binaryComputableInPolyTime d)

@[simp] theorem binaryMap_encode (d : ℕ) (q : Data) : binaryMap d (codec.encode q)=binary d q := by
  rw [binaryMap,codec.decode_encode,Option.getD_some]

end ImpDichotomy.Complexity.HomogeneousExpansionMachine
