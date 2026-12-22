import ImpDichotomy.Complexity.MachineIntParser
import ImpDichotomy.Complexity.MachineFilterStateMap
import ImpDichotomy.Complexity.InputCodec

/-!
# An actual finite-state rational-coefficient prefix parser

The signed numerator and positive denominator remain digit words on the
output stack. Canonical payload checks and positivity use only finite control.
The denominator/suffix phase reuses the checked integer parser's payload
states. The finite-filter compiler supplies a real linear-time TM2 machine.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

namespace CoefficientParserMachine

def splitSymbols : List PairSymbol → Option (Bits × List PairSymbol)
  | [] => none
  | .separator :: rest => some ([], rest)
  | .bit b :: rest => (fun result => (b :: result.1, result.2)) <$> splitSymbols rest

@[simp] theorem splitSymbols_encode (payload : Bits) (rest : List PairSymbol) :
    splitSymbols (payload.map .bit ++ .separator :: rest) = some (payload, rest) := by
  induction payload with
  | nil => rfl
  | cons b payload ih => simp [splitSymbols, ih]

def unsignedWord (numerator denominator : ℕ) (suffix : Bits) : List PairSymbol :=
  (encodeNat numerator).map .bit ++ .separator :: IntParserMachine.unsignedWord denominator suffix

def encodeData (result : RationalCoefficient × Bits) : List PairSymbol :=
  match result.1.numerator with
  | .ofNat n => .bit false :: unsignedWord n result.1.denominator result.2
  | .negSucc n => .bit true :: unsignedWord n result.1.denominator result.2

def decodeData : List PairSymbol → Option (RationalCoefficient × Bits)
  | .bit sign :: rest => do
    let (numPayload, rest') ← splitSymbols rest
    let (denPayload, suffixTokens) ← splitSymbols rest'
    let suffix ← decodeBitSymbols suffixTokens
    if canonicalNatBits numPayload && canonicalNatBits denPayload then
      let n := decodeNat numPayload
      let d := decodeNat denPayload
      if hd : 0 < d then some (⟨if sign then Int.negSucc n else Int.ofNat n, d, hd⟩, suffix)
      else none
    else none
  | _ => none

@[simp] theorem decodeData_encodeData (result : RationalCoefficient × Bits) :
    decodeData (encodeData result) = some result := by
  rcases result with ⟨⟨z, d, hd⟩, suffix⟩
  cases z <;> simp [encodeData, unsignedWord, IntParserMachine.unsignedWord,
    decodeData, canonicalNatBits_encode, hd]

def encodeOutput (result : Option (RationalCoefficient × Bits)) :
    List (FiniteFilterMachine.Symbol PairSymbol) :=
  FiniteFilterMachine.encode (encodeData <$> result)

def decodeOutput (tokens : List (FiniteFilterMachine.Symbol PairSymbol)) :
    Option (Option (RationalCoefficient × Bits)) := do
  let result ← FiniteFilterMachine.decode tokens
  match result with
  | none => some none
  | some word => some <$> decodeData word

@[simp] theorem decodeOutput_encodeOutput (result : Option (RationalCoefficient × Bits)) :
    decodeOutput (encodeOutput result) = some result := by
  cases result <;> simp [encodeOutput, decodeOutput]

def outputEncoding : FinEncoding (Option (RationalCoefficient × Bits)) where
  Γ := FiniteFilterMachine.Symbol PairSymbol
  encode := encodeOutput
  decode := decodeOutput
  decode_encode := decodeOutput_encodeOutput
  ΓFin := inferInstance

inductive Control
  | start
  | numeratorTag (last : Bool)
  | numeratorValue (last : Bool)
  | denominator (state : IntParserMachine.Control)
  deriving DecidableEq, Fintype

def filter : FiniteFilter Bool PairSymbol Control where
  start := .start
  step state bit :=
    match state with
    | .start => (.numeratorTag true, some (.bit bit))
    | .numeratorTag last =>
      if bit then (.numeratorValue last, none)
      else if last then (.denominator ⟨.tag, false⟩, some .separator)
      else (.denominator ⟨.bad, false⟩, none)
    | .numeratorValue _ => (.numeratorTag bit, some (.bit bit))
    | .denominator control =>
      let next := IntParserMachine.filter.step control bit
      (.denominator next.1, next.2)
  accept
    | .denominator control => IntParserMachine.filter.accept control
    | _ => false

abbrev finishFrom := filter.runFrom

theorem from_cons (state : Control) (bit : Bool) (input : Bits) :
    finishFrom state (bit :: input) =
      (fun word => (filter.step state bit).2.toList ++ word) <$>
        finishFrom (filter.step state bit).1 input :=
  FiniteFilter.runFrom_cons filter state bit input

theorem from_denominator (state : IntParserMachine.Control) (input : Bits) :
    finishFrom (.denominator state) input = IntParserMachine.finishFrom state input :=
  FiniteFilter.runFrom_stateMap IntParserMachine.filter filter Control.denominator
    (by intro s b; rfl) (by intro s; rfl) state input

theorem positivePayload_iff (payload : Bits) :
    payload.getLast?.getD false = true ↔ canonicalNatBits payload = true ∧ 0 < decodeNat payload := by
  cases hlast : payload.getLast? with
  | none =>
    have hempty := List.getLast?_eq_none_iff.mp hlast
    subst payload
    simp [canonicalNatBits, show decodeNat ([] : Bits) = 0 by decide]
  | some last =>
    cases last with
    | false => simp [canonicalNatBits, hlast]
    | true =>
      have hcanonical : canonicalNatBits payload = true := by simp [canonicalNatBits, hlast]
      have hpositive : 0 < decodeNat payload := by
        by_contra h
        have hzero : decodeNat payload = 0 := Nat.eq_zero_of_not_pos h
        have hempty := encodeNat_decode_of_canonical payload hcanonical
        rw [hzero] at hempty
        have hpayload : payload = [] := by
          simpa only [encodeNat, Nat.cast_zero, encodeNum] using hempty.symm
        rw [hpayload] at hlast
        cases hlast
      simp [canonicalNatBits, hlast, hpositive]

def positiveNatParse (input : Bits) : Option (ℕ × Bits) := do
  let result ← PrefixCodec.nat.parse input
  if 0 < result.1 then some result else none

theorem denominatorResult_eq_positiveNatParse (input : Bits) :
    IntParserMachine.tagResult false input =
      (fun result => IntParserMachine.unsignedWord result.1 result.2) <$> positiveNatParse input := by
  unfold positiveNatParse
  rw [NatParserMachine.nat_parse_eq_checkedPair]
  cases hp : PrefixCodec.parseFramedBits input with
  | none => simp [IntParserMachine.tagResult, PrefixCodec.bits, hp, NatParserMachine.checkedPair]
  | some result =>
    rcases result with ⟨payload, suffix⟩
    by_cases hpos : payload.getLast?.getD false = true
    · obtain ⟨hcanonical, hd⟩ := (positivePayload_iff payload).mp hpos
      simp [IntParserMachine.tagResult, PrefixCodec.bits, hp,
        NatParserMachine.checkedPair, hcanonical, hd,
        IntParserMachine.unsignedWord, IntParserMachine.rawWord, hpos,
        encodeNat_decode_of_canonical payload hcanonical]
    · have hnot : ¬ (canonicalNatBits payload = true ∧ 0 < decodeNat payload) :=
        (not_congr (positivePayload_iff payload)).mp hpos
      simp only [not_and_or] at hnot
      rcases hnot with hcanonical | hd
      · have hc : canonicalNatBits payload = false := Bool.eq_false_iff.mpr hcanonical
        simp [IntParserMachine.tagResult, PrefixCodec.bits, hp,
          NatParserMachine.checkedPair, hc, hpos]
      · cases hc : canonicalNatBits payload <;>
          simp [IntParserMachine.tagResult, PrefixCodec.bits, hp,
            NatParserMachine.checkedPair, hc, hd, hpos]

def numeratorResult (last : Bool) (input : Bits) : Option (List PairSymbol) :=
  match PrefixCodec.parseFramedBits input with
  | none => none
  | some (payload, suffix) =>
    if payload.getLast?.getD last then
      (fun word => payload.map .bit ++ .separator :: word) <$>
        finishFrom (.denominator ⟨.tag, false⟩) suffix
    else none

theorem from_numeratorTag (input : Bits) (last : Bool) :
    finishFrom (.numeratorTag last) input = numeratorResult last input := by
  induction input using List.twoStepInduction generalizing last with
  | nil => rfl
  | singleton tag => cases tag <;> cases last <;> rfl
  | cons_cons tag bit input ih =>
    cases tag with
    | false =>
      cases last <;> simp [from_cons, filter, from_denominator, IntParserMachine.filter, IntParserMachine.from_bad,
        numeratorResult, PrefixCodec.parseFramedBits]
    | true =>
      rw [from_cons]
      simp only [filter, if_true, Option.toList_none, List.nil_append]
      change Option.map (fun word : List PairSymbol => word)
        (finishFrom (.numeratorValue last) (bit :: input)) = _
      rw [Option.map_id', from_cons]
      simp only [filter, Option.toList_some, List.singleton_append, ih]
      cases hp : PrefixCodec.parseFramedBits input with
      | none => simp [numeratorResult, PrefixCodec.parseFramedBits, hp]
      | some result =>
        rcases result with ⟨payload, suffix⟩
        cases hc : payload.getLast?.getD bit <;>
          simp [numeratorResult, PrefixCodec.parseFramedBits, hp, List.getLast?_cons, hc, Function.comp_def]

def unsignedParsedWord (input : Bits) : Option (List PairSymbol) := do
  let (n, middle) ← PrefixCodec.nat.parse input
  let (d, suffix) ← positiveNatParse middle
  pure (unsignedWord n d suffix)

theorem numeratorResult_eq_unsignedParsedWord (input : Bits) :
    numeratorResult true input = unsignedParsedWord input := by
  unfold unsignedParsedWord
  rw [NatParserMachine.nat_parse_eq_checkedPair]
  cases hp : PrefixCodec.parseFramedBits input with
  | none => simp [numeratorResult, PrefixCodec.bits, hp, NatParserMachine.checkedPair]
  | some result =>
    rcases result with ⟨payload, suffix⟩
    cases hc : canonicalNatBits payload with
    | false =>
      have hc' : payload.getLast?.getD true = false := hc
      simp [numeratorResult, PrefixCodec.bits, hp, NatParserMachine.checkedPair, hc, hc']
    | true =>
      have hc' : payload.getLast?.getD true = true := hc
      simp only [numeratorResult, hp, hc', PrefixCodec.bits,
        NatParserMachine.checkedPair, hc, ↓reduceIte]
      rw [from_denominator, IntParserMachine.from_tag, denominatorResult_eq_positiveNatParse]
      cases hden : positiveNatParse suffix with
      | none => simp [hden]
      | some result =>
        rcases result with ⟨d, tail⟩
        simp [hden, unsignedWord, encodeNat_decode_of_canonical payload hc]

theorem run_eq_coefficient_parse (input : Bits) :
    filter.run input = encodeData <$> BinaryInput.rationalCodec.parse input := by
  cases input with
  | nil => rfl
  | cons sign input =>
    change finishFrom .start (sign :: input) = _
    rw [from_cons]
    simp only [filter, Option.toList_some, List.singleton_append, from_numeratorTag,
      numeratorResult_eq_unsignedParsedWord]
    cases hn : PrefixCodec.nat.parse input with
    | none =>
      simp [unsignedParsedWord, hn, BinaryInput.rationalCodec, PrefixCodec.ofEquiv,
        PrefixCodec.subtype, PrefixCodec.prod, PrefixCodec.int]
    | some result =>
      rcases result with ⟨n, middle⟩
      cases hd : PrefixCodec.nat.parse middle with
      | none =>
        simp [unsignedParsedWord, positiveNatParse, hn, hd, BinaryInput.rationalCodec,
          PrefixCodec.ofEquiv, PrefixCodec.subtype, PrefixCodec.prod, PrefixCodec.int]
      | some result =>
        rcases result with ⟨d, suffix⟩
        by_cases hpos : 0 < d
        · cases sign <;>
            simp [unsignedParsedWord, positiveNatParse, hn, hd, hpos,
              BinaryInput.rationalCodec, PrefixCodec.ofEquiv, PrefixCodec.subtype,
              PrefixCodec.prod, PrefixCodec.int, BinaryInput.rationalDataEquiv, encodeData]
        · simp [unsignedParsedWord, positiveNatParse, hn, hd, hpos,
            BinaryInput.rationalCodec, PrefixCodec.ofEquiv, PrefixCodec.subtype,
            PrefixCodec.prod, PrefixCodec.int]

end CoefficientParserMachine

/-- The actual coefficient prefix parser has finite control and a linear
machine bound even though its numerator and denominator are unbounded. -/
noncomputable def coefficientPrefixParserComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding CoefficientParserMachine.outputEncoding
      BinaryInput.rationalCodec.parse where
  tm := FiniteFilterMachine.computer CoefficientParserMachine.filter
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun input := by
    change TM2OutputsInTime (FiniteFilterMachine.computer CoefficientParserMachine.filter) (input.map id)
      (some ((CoefficientParserMachine.encodeOutput (BinaryInput.rationalCodec.parse input)).map id))
      ((2 * Polynomial.X + 2).eval input.length)
    have h := FiniteFilterMachine.computer_outputs CoefficientParserMachine.filter input
    rw [CoefficientParserMachine.run_eq_coefficient_parse] at h
    simpa [CoefficientParserMachine.encodeOutput] using h

theorem polynomialTime_coefficientPrefixParser :
    PolynomialTime bitsEncoding CoefficientParserMachine.outputEncoding BinaryInput.rationalCodec.parse :=
  ⟨coefficientPrefixParserComputableInPolyTime⟩

end ImpDichotomy.Complexity
