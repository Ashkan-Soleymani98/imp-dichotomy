import ImpDichotomy.Complexity.MachineIntConversion
import ImpDichotomy.Complexity.MachineCoefficientParser
import ImpDichotomy.Complexity.MachineRawFractionArithmetic

/-! # Converting coefficient parser predecessor magnitudes

The already checked integer carry program passes an arbitrary token tail
unchanged. Here that tail contains the denominator, its second separator,
and the bit suffix. The result uses the true absolute numerator magnitude.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace CoefficientConversionMachine

def parserDataEncoding : FinEncoding (RationalCoefficient × Bits) where
  Γ := PairSymbol
  encode := CoefficientParserMachine.encodeData
  decode := CoefficientParserMachine.decodeData
  decode_encode := CoefficientParserMachine.decodeData_encodeData
  ΓFin := inferInstance

def encodeData (result : RationalCoefficient × Bits) : List PairSymbol :=
  (IntMagnitudeMachine.encode result.1.numerator).map .bit ++ .separator ::
    (encodeNat result.1.denominator).map .bit ++ .separator :: result.2.map .bit

def decodeData (word : List PairSymbol) : Option (RationalCoefficient × Bits) := do
  let (numBits, rest) ← CoefficientParserMachine.splitSymbols word
  let numerator ← IntMagnitudeMachine.decode numBits
  let (denBits, suffixTokens) ← CoefficientParserMachine.splitSymbols rest
  let suffix ← decodeBitSymbols suffixTokens
  if canonicalNatBits denBits then
    let denominator := decodeNat denBits
    if positive : 0 < denominator then some (⟨numerator, denominator, positive⟩, suffix) else none
  else none

@[simp] theorem decodeData_encodeData (result : RationalCoefficient × Bits) :
    decodeData (encodeData result) = some result := by
  rcases result with ⟨⟨z, d, hd⟩, suffix⟩
  simp [decodeData, encodeData, CoefficientParserMachine.splitSymbols_encode,
    canonicalNatBits_encode, hd]

def dataEncoding : FinEncoding (RationalCoefficient × Bits) where
  Γ := PairSymbol
  encode := encodeData
  decode := decodeData
  decode_encode := decodeData_encodeData
  ΓFin := inferInstance

/-- The original carry machine works with arbitrary token tails, including
the denominator separator that is absent in an integer parser's bit suffix. -/
def carry_outputs (sign : Bool) (payload : Bits) (tail : List PairSymbol) :
    TM2OutputsInTime IntConversionMachine.computer
      (.bit sign :: payload.map .bit ++ .separator :: tail)
      (some (.bit sign :: (IncrementMachine.withCarry sign payload).map .bit ++ .separator :: tail))
      (3 * (payload.length + tail.length + 2) + 3) := by
  have hstart : EvalsToInTime IntConversionMachine.computer.step
      (initList IntConversionMachine.computer (.bit sign :: payload.map .bit ++ .separator :: tail))
      (some (IntConversionMachine.cfg .scan sign (payload.map .bit ++ .separator :: tail) [.bit sign] [])) 1 := by
    rw [IntConversionMachine.init_eq_cfg]
    exact ⟨⟨1, IntConversionMachine.start_step sign _⟩, le_refl _⟩
  have hs := IntConversionMachine.scan_run sign payload tail [.bit sign] []
  have ht := IntConversionMachine.suffix_run tail
    (.separator :: ((IncrementMachine.withCarry sign payload).map .bit).reverse ++ [.bit sign]) []
  have hr := IntConversionMachine.reverse_run
    (tail.reverse ++ (.separator :: ((IncrementMachine.withCarry sign payload).map .bit).reverse ++ [.bit sign])) []
  have hword : (tail.reverse ++ (.separator :: ((IncrementMachine.withCarry sign payload).map PairSymbol.bit).reverse ++
      [PairSymbol.bit sign])).reverse ++ [] =
      .bit sign :: (IncrementMachine.withCarry sign payload).map .bit ++ .separator :: tail := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [hword] at hr
  have h1 := EvalsToInTime.trans IntConversionMachine.computer.step _ _ _ _ _ hstart hs
  have h2 := EvalsToInTime.trans IntConversionMachine.computer.step _ _ _ _ _ h1 ht
  have h := EvalsToInTime.trans IntConversionMachine.computer.step _ _ _ _ _ h2 hr
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  have hlength := IncrementMachine.withCarry_length_le sign payload
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_map,
    List.length_nil] at *
  omega

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime parserDataEncoding dataEncoding id where
  tm := IntConversionMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 3 * Polynomial.X + 3
  outputsFun result := by
    change TM2OutputsInTime IntConversionMachine.computer
      ((CoefficientParserMachine.encodeData result).map id) (some ((encodeData result).map id))
      ((3 * Polynomial.X + 3).eval (CoefficientParserMachine.encodeData result).length)
    rcases result with ⟨⟨z, d, hd⟩, suffix⟩
    cases z with
    | ofNat n =>
      convert (carry_outputs false (encodeNat n) ((encodeNat d).map .bit ++ .separator :: suffix.map .bit)) using 1 <;>
        simp [CoefficientParserMachine.encodeData, CoefficientParserMachine.unsignedWord,
        IntParserMachine.unsignedWord, encodeData, IntMagnitudeMachine.encode,
        IntMagnitudeMachine.negative, IncrementMachine.withCarry, List.append_assoc, Nat.add_assoc,
        List.length_append, List.length_cons, List.length_map]
    | negSucc n =>
      convert (carry_outputs true (encodeNat n) ((encodeNat d).map .bit ++ .separator :: suffix.map .bit)) using 1 <;>
        simp [CoefficientParserMachine.encodeData, CoefficientParserMachine.unsignedWord,
        IntParserMachine.unsignedWord, encodeData, IntMagnitudeMachine.encode,
        IntMagnitudeMachine.negative, IncrementMachine.withCarry,
        IncrementMachine.increment_encodeNat, List.append_assoc, Nat.add_assoc,
        List.length_append, List.length_cons, List.length_map]

end CoefficientConversionMachine

end ImpDichotomy.Complexity
