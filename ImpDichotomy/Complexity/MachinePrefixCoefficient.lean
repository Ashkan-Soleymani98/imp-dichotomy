import ImpDichotomy.Complexity.MachineCoefficientConversion
import ImpDichotomy.Complexity.MachineOptionMap
import ImpDichotomy.Complexity.MachinePrefixResultEncoding

namespace ImpDichotomy.Complexity.PrefixParserMachine

open Turing Computability MachineComposition

namespace CoefficientAdapter

inductive Mode | numerator | denominator | suffix deriving DecidableEq, Fintype

def bitLetter : Mode → Bool → ResultSymbol (ProductMachine.Symbol Bool Bool)
  | .numerator, bit => .letter (.left (.left bit))
  | .denominator, bit => .letter (.left (.right bit))
  | .suffix, bit => .letter (.right bit)

@[simp] theorem bitLetter_numerator : bitLetter .numerator = (fun bit => .letter (.left (.left bit))) := rfl
@[simp] theorem bitLetter_denominator : bitLetter .denominator = (fun bit => .letter (.left (.right bit))) := rfl
@[simp] theorem bitLetter_suffix : bitLetter .suffix = (fun bit => .letter (.right bit)) := rfl

def nextMode : Mode → Mode
  | .numerator => .denominator
  | .denominator | .suffix => .suffix

def separatorLetter : Mode → ResultSymbol (ProductMachine.Symbol Bool Bool)
  | .numerator => .letter (.left .separator)
  | .denominator | .suffix => .letter .separator

def filter : FiniteFilter (FiniteFilterMachine.Symbol PairSymbol)
    (ResultSymbol (ProductMachine.Symbol Bool Bool)) Mode where
  start := .numerator
  step mode token := match token with
    | .failure => (mode, some .failure)
    | .success => (.numerator, some .success)
    | .letter (.bit bit) => (mode, some (bitLetter mode bit))
    | .letter .separator => (nextMode mode, some (separatorLetter mode))
  accept _ := true

theorem from_bits (mode : Mode) (bits : Bits) (rest : List (FiniteFilterMachine.Symbol PairSymbol)) :
    filter.runFrom mode ((bits.map PairSymbol.bit).map .letter ++ rest) =
      (fun word => bits.map (bitLetter mode) ++ word) <$> filter.runFrom mode rest := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, FiniteFilter.runFrom_cons]
    change (fun word => bitLetter mode b :: word) <$>
      filter.runFrom mode ((bits.map PairSymbol.bit).map .letter ++ rest) = _
    rw [ih]
    rfl

theorem from_success (rest : List (FiniteFilterMachine.Symbol PairSymbol)) :
    filter.runFrom .numerator (.success :: rest) =
      (fun word => .success :: word) <$> filter.runFrom .numerator rest := by
  rw [FiniteFilter.runFrom_cons]
  rfl

theorem from_separator (mode : Mode) (rest : List (FiniteFilterMachine.Symbol PairSymbol)) :
    filter.runFrom mode (.letter .separator :: rest) =
      (fun word => separatorLetter mode :: word) <$> filter.runFrom (nextMode mode) rest := by
  rw [FiniteFilter.runFrom_cons]
  rfl

theorem from_bits_nil (mode : Mode) (bits : Bits) :
    filter.runFrom mode ((bits.map PairSymbol.bit).map .letter) = some (bits.map (bitLetter mode)) := by
  have h := from_bits mode bits []
  simpa [FiniteFilter.runFrom, FiniteFilter.scan, filter] using h

theorem encode_some (c : RationalCoefficient) (suffix : Bits) :
    encodeResult RawFractionMachine.encoding (some (c, suffix)) =
      .success :: (IntMagnitudeMachine.encode c.numerator).map (bitLetter .numerator) ++
        separatorLetter .numerator :: (encodeNat c.denominator).map (bitLetter .denominator) ++
        separatorLetter .denominator :: suffix.map (bitLetter .suffix) := by
  simp [encodeResult_some, RawFractionMachine.encoding, RawFractionMachine.encode,
    ProductMachine.encode, separatorLetter, List.map_append, List.map_cons,
    List.map_map, Function.comp_def, List.append_assoc]

theorem run_encode (result : Option (RationalCoefficient × Bits)) :
    filter.run ((ListIndexMachine.optionEncoding CoefficientConversionMachine.dataEncoding).encode result) =
      some (encodeResult RawFractionMachine.encoding result) := by
  cases result with
  | none => rfl
  | some pair =>
    rcases pair with ⟨c, suffix⟩
    change filter.runFrom .numerator (.success :: (CoefficientConversionMachine.encodeData (c, suffix)).map .letter) = _
    simp only [CoefficientConversionMachine.encodeData, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append]
    rw [from_success, from_bits, from_separator]
    change (fun word => .success :: word) <$>
      (fun word => (IntMagnitudeMachine.encode c.numerator).map (bitLetter .numerator) ++ word) <$>
        (fun word => separatorLetter .numerator :: word) <$>
          filter.runFrom .denominator (((encodeNat c.denominator).map PairSymbol.bit).map .letter ++
            .letter .separator :: (suffix.map PairSymbol.bit).map .letter) = _
    rw [from_bits, from_separator]
    change (fun word => .success :: word) <$>
      (fun word => (IntMagnitudeMachine.encode c.numerator).map (bitLetter .numerator) ++ word) <$>
        (fun word => separatorLetter .numerator :: word) <$>
          (fun word => (encodeNat c.denominator).map (bitLetter .denominator) ++ word) <$>
            (fun word => separatorLetter .denominator :: word) <$>
              filter.runFrom .suffix ((suffix.map PairSymbol.bit).map .letter) = _
    rw [from_bits_nil, encode_some]
    simp only [List.append_assoc, List.cons_append]
    rfl

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ListIndexMachine.optionEncoding CoefficientConversionMachine.dataEncoding)
      (resultEncoding RawFractionMachine.encoding) id :=
  encodedFiniteFilterComputableInPolyTime _ _ id filter run_encode

end CoefficientAdapter

noncomputable def coefficientComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding RawFractionMachine.encoding) BinaryInput.rationalCodec.parse := by
  let hpOld := coefficientPrefixParserComputableInPolyTime
  let hp : TM2ComputableInPolyTime bitsEncoding
      (ListIndexMachine.optionEncoding CoefficientConversionMachine.parserDataEncoding) BinaryInput.rationalCodec.parse := {
    tm := hpOld.tm
    inputAlphabet := hpOld.inputAlphabet
    outputAlphabet := hpOld.outputAlphabet
    time := hpOld.time
    outputsFun input := hpOld.outputsFun input
  }
  let hconvert := optionMapComputableInPolyTime CoefficientConversionMachine.parserDataEncoding
    CoefficientConversionMachine.dataEncoding id (RationalCoefficient.rawZero, [])
    CoefficientConversionMachine.computableInPolyTime
  have hconvert' : TM2ComputableInPolyTime
      (ListIndexMachine.optionEncoding CoefficientConversionMachine.parserDataEncoding)
      (ListIndexMachine.optionEncoding CoefficientConversionMachine.dataEncoding) id := by
    have heq : Option.map (id : RationalCoefficient × Bits → RationalCoefficient × Bits) = id := by
      funext result
      cases result <;> rfl
    simpa only [heq] using hconvert
  simpa only [Function.id_comp] using
    MachineComposition.comp (MachineComposition.comp hp hconvert') CoefficientAdapter.computableInPolyTime

end ImpDichotomy.Complexity.PrefixParserMachine
