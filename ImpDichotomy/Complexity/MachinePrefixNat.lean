import ImpDichotomy.Complexity.MachineFilterReencode
import ImpDichotomy.Complexity.MachinePrefixUnit
import ImpDichotomy.Complexity.MachineNatParser

namespace ImpDichotomy.Complexity.PrefixParserMachine

open Turing Computability MachineComposition

namespace NatAdapter

def bitLetter (suffix : Bool) (bit : Bool) : ResultSymbol Bool :=
  if suffix then .letter (.right bit) else .letter (.left bit)

@[simp] theorem bitLetter_false : bitLetter false = (fun bit => .letter (.left bit)) := rfl
@[simp] theorem bitLetter_true : bitLetter true = (fun bit => .letter (.right bit)) := rfl

def filter : FiniteFilter UnframingMachine.Symbol (ResultSymbol Bool) Bool where
  start := false
  step state token := match token with
    | .failure => (state, some .failure)
    | .success => (false, some .success)
    | .delimiter => (true, some (.letter .separator))
    | .bit bit => (state, some (bitLetter state bit))
  accept _ := true

theorem from_bits (state : Bool) (bits : Bits) (rest : List UnframingMachine.Symbol) :
    filter.runFrom state (bits.map .bit ++ rest) =
      (fun word => bits.map (bitLetter state) ++ word) <$> filter.runFrom state rest := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [List.map_cons, List.cons_append, FiniteFilter.runFrom_cons]
    change (fun word => bitLetter state b :: word) <$>
      filter.runFrom state (bits.map .bit ++ rest) = _
    rw [ih]
    rfl

theorem from_success (rest : List UnframingMachine.Symbol) :
    filter.runFrom false (.success :: rest) =
      (fun word => .success :: word) <$> filter.runFrom false rest := by
  rw [FiniteFilter.runFrom_cons]
  rfl

theorem from_delimiter (state : Bool) (rest : List UnframingMachine.Symbol) :
    filter.runFrom state (.delimiter :: rest) =
      (fun word => .letter .separator :: word) <$> filter.runFrom true rest := by
  rw [FiniteFilter.runFrom_cons]
  rfl

theorem from_bits_nil (state : Bool) (bits : Bits) :
    filter.runFrom state (bits.map .bit) = some (bits.map (bitLetter state)) := by
  have h := from_bits state bits []
  simpa [FiniteFilter.runFrom, FiniteFilter.scan, filter] using h

theorem run_encode (result : Option (ℕ × Bits)) :
    filter.run (NatParserMachine.encodeOutput result) =
      some (encodeResult finEncodingNatBool result) := by
  change filter.runFrom false (NatParserMachine.encodeOutput result) = _
  cases result with
  | none => rfl
  | some pair =>
    rcases pair with ⟨n, suffix⟩
    simp only [NatParserMachine.encodeOutput, from_success, from_bits, from_delimiter,
      from_bits_nil]
    simp only [bitLetter_false, bitLetter_true, encodeResult_some, finEncodingNatBool, encodingNatBool]
    rfl

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime NatParserMachine.outputEncoding (resultEncoding finEncodingNatBool) id :=
  encodedFiniteFilterComputableInPolyTime NatParserMachine.outputEncoding
    (resultEncoding finEncodingNatBool) id filter run_encode

end NatAdapter

noncomputable def natComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding finEncodingNatBool) PrefixCodec.nat.parse := by
  simpa only [Function.id_comp] using
    MachineComposition.comp natPrefixParserComputableInPolyTime NatAdapter.computableInPolyTime

end ImpDichotomy.Complexity.PrefixParserMachine
