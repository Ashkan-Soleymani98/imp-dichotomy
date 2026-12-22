import ImpDichotomy.Complexity.MachinePrefixNat
import ImpDichotomy.Complexity.MachinePrefixCoefficient
import ImpDichotomy.Complexity.MachinePrefixProduct
import ImpDichotomy.Complexity.MachinePrefixDecode
import ImpDichotomy.Complexity.UnboundedInputCodec

/-! # The complete raw numbered input parser on actual finite TM2 machines

These ordinary product/list parsers preserve the existing external binary
syntax. Relation, variable, arity and degree bounds are validated afterward;
the separate unbounded-codec correctness theorems prove that this preserves
the original dependent input decoder on every bit word.
-/

namespace ImpDichotomy.Complexity.UnboundedParserMachine

open Turing Computability PrefixParserMachine

def natListEncoding : FinEncoding (List ℕ) := FoldMachine.listEncoding finEncodingNatBool
def constraintEncoding : FinEncoding BinaryInput.Unbounded.ConstraintData :=
  ProductMachine.encoding finEncodingNatBool natListEncoding
def termEncoding : FinEncoding BinaryInput.Unbounded.TermData :=
  ProductMachine.encoding RawFractionMachine.encoding natListEncoding
def declarationEncoding : FinEncoding (List Unit) := FoldMachine.listEncoding unitEncoding
def constraintListEncoding : FinEncoding (List BinaryInput.Unbounded.ConstraintData) :=
  FoldMachine.listEncoding constraintEncoding
def termListEncoding : FinEncoding (List BinaryInput.Unbounded.TermData) :=
  FoldMachine.listEncoding termEncoding
def inputEncoding : FinEncoding BinaryInput.Unbounded.InputData :=
  ProductMachine.encoding declarationEncoding (ProductMachine.encoding constraintListEncoding termListEncoding)

noncomputable def natListComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding natListEncoding) (PrefixCodec.list PrefixCodec.nat).parse :=
  ListParserMachine.computableInPolyTime _ _ natComputableInPolyTime PrefixCodec.nat_exact

noncomputable def constraintComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding constraintEncoding) BinaryInput.Unbounded.constraintCodec.parse :=
  ProductParserMachine.computableInPolyTime _ _ _ _ natComputableInPolyTime natListComputableInPolyTime
    PrefixCodec.nat_exact PrefixCodec.nat_exact.list

noncomputable def termComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding termEncoding) BinaryInput.Unbounded.termCodec.parse :=
  ProductParserMachine.computableInPolyTime _ _ _ _ coefficientComputableInPolyTime natListComputableInPolyTime
    BinaryInput.rationalCodec_exact PrefixCodec.nat_exact.list

noncomputable def constraintListComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding constraintListEncoding)
      (PrefixCodec.list BinaryInput.Unbounded.constraintCodec).parse :=
  ListParserMachine.computableInPolyTime _ _ constraintComputableInPolyTime BinaryInput.Unbounded.constraintCodec_exact

noncomputable def termListComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding termListEncoding)
      (PrefixCodec.list BinaryInput.Unbounded.termCodec).parse :=
  ListParserMachine.computableInPolyTime _ _ termComputableInPolyTime BinaryInput.Unbounded.termCodec_exact

noncomputable def parseComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding inputEncoding) BinaryInput.Unbounded.inputCodec.parse := by
  let htail := ProductParserMachine.computableInPolyTime _ _ _ _
    constraintListComputableInPolyTime termListComputableInPolyTime
    BinaryInput.Unbounded.constraintCodec_exact.list BinaryInput.Unbounded.termCodec_exact.list
  exact ProductParserMachine.computableInPolyTime _ _ _ _ unitListComputableInPolyTime htail
    PrefixCodec.unit_exact.list
    (BinaryInput.Unbounded.constraintCodec_exact.list.prod BinaryInput.Unbounded.termCodec_exact.list)

noncomputable def decodeComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (ListIndexMachine.optionEncoding inputEncoding) BinaryInput.Unbounded.inputCodec.decode :=
  PrefixParserMachine.decodeComputableInPolyTime inputEncoding BinaryInput.Unbounded.inputCodec parseComputableInPolyTime

theorem polynomialTime_parse :
    PolynomialTime bitsEncoding (resultEncoding inputEncoding) BinaryInput.Unbounded.inputCodec.parse :=
  ⟨parseComputableInPolyTime⟩

theorem polynomialTime_decode :
    PolynomialTime bitsEncoding (ListIndexMachine.optionEncoding inputEncoding) BinaryInput.Unbounded.inputCodec.decode :=
  ⟨decodeComputableInPolyTime⟩

end ImpDichotomy.Complexity.UnboundedParserMachine
