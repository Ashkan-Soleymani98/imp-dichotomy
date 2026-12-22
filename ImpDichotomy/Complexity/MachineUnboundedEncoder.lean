import ImpDichotomy.Complexity.MachinePrefixIntEncoder
import ImpDichotomy.Complexity.MachineUnboundedParser

/-! # An actual polynomial-time writer for the original raw binary syntax

Every list/product writer is compiled from checked source machines. Negative
numerators are converted from absolute to predecessor magnitude by actual
binary subtraction. No bounds on variable counts or coefficient values are
assumed: every output is the exact existing unbounded codec word.
-/

namespace ImpDichotomy.Complexity.UnboundedEncoderMachine

open Turing Computability PrefixEncoderMachine

noncomputable def natListComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.natListEncoding bitsEncoding (PrefixCodec.list PrefixCodec.nat).encode :=
  listComputableInPolyTime finEncodingNatBool PrefixCodec.nat PrefixEncoderMachine.natComputableInPolyTime

noncomputable def constraintComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding bitsEncoding BinaryInput.Unbounded.constraintCodec.encode :=
  productComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding _ _
    PrefixEncoderMachine.natComputableInPolyTime natListComputableInPolyTime

noncomputable def termComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.termEncoding bitsEncoding BinaryInput.Unbounded.termCodec.encode :=
  productComputableInPolyTime RawFractionMachine.encoding UnboundedParserMachine.natListEncoding _ _
    PrefixEncoderMachine.coefficientComputableInPolyTime natListComputableInPolyTime

noncomputable def constraintListComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintListEncoding bitsEncoding
      (PrefixCodec.list BinaryInput.Unbounded.constraintCodec).encode :=
  listComputableInPolyTime UnboundedParserMachine.constraintEncoding _ constraintComputableInPolyTime

noncomputable def termListComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.termListEncoding bitsEncoding
      (PrefixCodec.list BinaryInput.Unbounded.termCodec).encode :=
  listComputableInPolyTime UnboundedParserMachine.termEncoding _ termComputableInPolyTime

noncomputable def declarationsComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.declarationEncoding bitsEncoding
      (PrefixCodec.list PrefixCodec.unit).encode :=
  listComputableInPolyTime PrefixParserMachine.unitEncoding _ PrefixEncoderMachine.unitComputableInPolyTime

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding bitsEncoding BinaryInput.Unbounded.inputCodec.encode := by
  let hbody := productComputableInPolyTime UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding
    _ _ constraintListComputableInPolyTime termListComputableInPolyTime
  exact productComputableInPolyTime UnboundedParserMachine.declarationEncoding
    (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding UnboundedParserMachine.termListEncoding)
    _ _ declarationsComputableInPolyTime hbody

theorem polynomialTime :
    PolynomialTime UnboundedParserMachine.inputEncoding bitsEncoding BinaryInput.Unbounded.inputCodec.encode :=
  ⟨computableInPolyTime⟩

end ImpDichotomy.Complexity.UnboundedEncoderMachine
