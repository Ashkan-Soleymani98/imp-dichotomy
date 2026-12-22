import ImpDichotomy.Complexity.MachineFiniteFilter
import ImpDichotomy.Complexity.MachineNatParser

/-!
# An actual finite-state machine for integer prefix parsing

The finite control stores only its parser mode and the last payload bit.
The sign and binary magnitude are emitted as symbols, followed by a distinct
separator and the retained suffix. Invalid or incomplete inputs discard all
provisional output. The finite-filter compiler gives a `2n+2` step bound.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

namespace IntParserMachine

def unsignedWord (n : ℕ) (suffix : Bits) : List PairSymbol :=
  (encodeNat n).map .bit ++ .separator :: suffix.map .bit

def encodeData : ℤ × Bits → List PairSymbol
  | (.ofNat n, suffix) => .bit false :: unsignedWord n suffix
  | (.negSucc n, suffix) => .bit true :: unsignedWord n suffix

def decodeData : List PairSymbol → Option (ℤ × Bits)
  | .bit sign :: rest => do
    let (payload, suffix) ← decodePairSymbols rest
    if canonicalNatBits payload then
      some ((if sign then Int.negSucc (decodeNat payload) else Int.ofNat (decodeNat payload)), suffix)
    else none
  | _ => none

@[simp]
theorem decodeData_encodeData (result : ℤ × Bits) : decodeData (encodeData result) = some result := by
  rcases result with ⟨z, suffix⟩
  cases z <;> simp [encodeData, unsignedWord, decodeData, decodePairSymbols_encode,
    canonicalNatBits_encode]

def encodeOutput (result : Option (ℤ × Bits)) : List (FiniteFilterMachine.Symbol PairSymbol) :=
  FiniteFilterMachine.encode (encodeData <$> result)

def decodeOutput (tokens : List (FiniteFilterMachine.Symbol PairSymbol)) :
    Option (Option (ℤ × Bits)) := do
  let result ← FiniteFilterMachine.decode tokens
  match result with
  | none => some none
  | some word => some <$> decodeData word

@[simp]
theorem decodeOutput_encodeOutput (result : Option (ℤ × Bits)) :
    decodeOutput (encodeOutput result) = some result := by
  cases result <;> simp [encodeOutput, decodeOutput]

def outputEncoding : FinEncoding (Option (ℤ × Bits)) where
  Γ := FiniteFilterMachine.Symbol PairSymbol
  encode := encodeOutput
  decode := decodeOutput
  decode_encode := decodeOutput_encodeOutput
  ΓFin := inferInstance

inductive Mode
  | start
  | tag
  | value
  | suffix
  | bad
  deriving DecidableEq, Fintype

structure Control where
  mode : Mode
  last : Bool
  deriving DecidableEq, Fintype

def filter : FiniteFilter Bool PairSymbol Control where
  start := ⟨.start, true⟩
  step control bit :=
    match control.mode with
    | .start => (⟨.tag, true⟩, some (.bit bit))
    | .tag =>
      if bit then (⟨.value, control.last⟩, none)
      else if control.last then (⟨.suffix, true⟩, some .separator)
      else (⟨.bad, false⟩, none)
    | .value => (⟨.tag, bit⟩, some (.bit bit))
    | .suffix => (control, some (.bit bit))
    | .bad => (⟨.bad, false⟩, none)
  accept control := decide (control.mode = .suffix)

def finishFrom (control : Control) (input : Bits) : Option (List PairSymbol) :=
  let result := filter.scan control input
  if filter.accept result.1 then some (result.2.filterMap id) else none

theorem from_cons (control : Control) (bit : Bool) (input : Bits) :
    finishFrom control (bit :: input) =
      (fun word => (filter.step control bit).2.toList ++ word) <$>
        finishFrom (filter.step control bit).1 input := by
  cases hs : filter.scan (filter.step control bit).1 input with
  | mk state emissions =>
    cases ha : filter.accept state <;> cases he : (filter.step control bit).2 <;>
      simp [finishFrom, FiniteFilter.scan, hs, ha, he]

theorem from_suffix (input : Bits) (last : Bool) :
    finishFrom ⟨.suffix, last⟩ input = some (input.map PairSymbol.bit) := by
  induction input with
  | nil => rfl
  | cons b input ih => simpa [from_cons, filter] using congrArg (Option.map (List.cons (.bit b))) ih

theorem from_bad (input : Bits) : finishFrom ⟨.bad, false⟩ input = none := by
  induction input with
  | nil => rfl
  | cons b input ih =>
    rw [from_cons]
    change (fun word => word) <$> finishFrom ⟨.bad, false⟩ input = none
    rw [ih]
    rfl

def rawWord (payload suffix : Bits) : List PairSymbol :=
  payload.map .bit ++ .separator :: suffix.map .bit

def tagResult (last : Bool) (input : Bits) : Option (List PairSymbol) :=
  match PrefixCodec.parseFramedBits input with
  | none => none
  | some (payload, suffix) =>
    if payload.getLast?.getD last then some (rawWord payload suffix) else none

theorem from_tag (input : Bits) (last : Bool) : finishFrom ⟨.tag, last⟩ input = tagResult last input := by
  induction input using List.twoStepInduction generalizing last with
  | nil => rfl
  | singleton tag =>
    cases tag <;> cases last <;> rfl
  | cons_cons tag bit input ih =>
    cases tag with
    | false =>
      cases last <;> simp [from_cons, filter, from_bad, from_suffix,
        tagResult, PrefixCodec.parseFramedBits, rawWord]
    | true =>
      rw [from_cons]
      simp only [filter, if_true, Option.toList_none, List.nil_append]
      change Option.map (fun word : List PairSymbol => word)
        (finishFrom ⟨.value, last⟩ (bit :: input)) = _
      rw [Option.map_id']
      rw [from_cons]
      simp only [filter, Option.toList_some, List.singleton_append, ih]
      cases hp : PrefixCodec.parseFramedBits input with
      | none => simp [tagResult, PrefixCodec.parseFramedBits, hp]
      | some ps =>
        rcases ps with ⟨payload, suffix⟩
        simp [tagResult, PrefixCodec.parseFramedBits, hp, rawWord, List.getLast?_cons]

theorem tagResult_eq_nat_parse (input : Bits) :
    tagResult true input = (fun ns => unsignedWord ns.1 ns.2) <$> PrefixCodec.nat.parse input := by
  rw [NatParserMachine.nat_parse_eq_checkedPair]
  cases hp : PrefixCodec.parseFramedBits input with
  | none => simp [tagResult, PrefixCodec.bits, hp, NatParserMachine.checkedPair]
  | some ps =>
    rcases ps with ⟨payload, suffix⟩
    cases hc : canonicalNatBits payload with
    | false =>
      have hc' : payload.getLast?.getD true = false := hc
      simp [tagResult, PrefixCodec.bits, hp, NatParserMachine.checkedPair,
        canonicalNatBits, hc']
    | true =>
      have hc' : payload.getLast?.getD true = true := hc
      simp [tagResult, PrefixCodec.bits, hp, NatParserMachine.checkedPair,
        unsignedWord, rawWord, canonicalNatBits, hc',
        encodeNat_decode_of_canonical payload hc]

theorem run_eq_int_parse (input : Bits) :
    filter.run input = encodeData <$> PrefixCodec.int.parse input := by
  cases input with
  | nil => rfl
  | cons sign input =>
    change finishFrom filter.start (sign :: input) = _
    rw [from_cons]
    simp only [filter, Option.toList_some, List.singleton_append,
      from_tag, tagResult_eq_nat_parse]
    cases hp : PrefixCodec.nat.parse input with
    | none => simp [PrefixCodec.int, hp]
    | some ps =>
      rcases ps with ⟨n, suffix⟩
      cases sign <;> simp [PrefixCodec.int, hp, encodeData]

end IntParserMachine

/-- A genuine finite-control polynomial-time machine for the project's actual
integer prefix parser. Magnitudes remain in the emitted binary word. -/
noncomputable def intPrefixParserComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding IntParserMachine.outputEncoding PrefixCodec.int.parse where
  tm := FiniteFilterMachine.computer IntParserMachine.filter
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun input := by
    change TM2OutputsInTime (FiniteFilterMachine.computer IntParserMachine.filter) (input.map id)
      (some ((IntParserMachine.encodeOutput (PrefixCodec.int.parse input)).map id))
      ((2 * Polynomial.X + 2).eval input.length)
    have h := FiniteFilterMachine.computer_outputs IntParserMachine.filter input
    rw [IntParserMachine.run_eq_int_parse] at h
    simpa [IntParserMachine.encodeOutput] using h

theorem polynomialTime_intPrefixParser :
    PolynomialTime bitsEncoding IntParserMachine.outputEncoding PrefixCodec.int.parse :=
  ⟨intPrefixParserComputableInPolyTime⟩

end ImpDichotomy.Complexity
