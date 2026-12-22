import ImpDichotomy.Complexity.MachineFraming
import ImpDichotomy.Complexity.MachineFilterReencode
import ImpDichotomy.Complexity.MachineFilterStateMap
import ImpDichotomy.Complexity.MachineFoldEncoding

/-! # An actual adapter from ordinary bit words to encoded Boolean lists -/

namespace ImpDichotomy.Complexity.BooleanListEncodingMachine

open Turing Computability MachineComposition

inductive State | start | bit | boundary
  deriving DecidableEq, Fintype

def filter : FiniteFilter Bool (FoldMachine.ListSymbol Bool) State where
  start := .start
  step state b := match state with
    | .start => (.bit,none)
    | .bit => (.boundary,some (.data b))
    | .boundary => (.bit,some .separator)
  accept _ := true

theorem boundary_run (xs : Bits) :
    filter.runFrom .boundary (PrefixCodec.frameBits xs) =
      some (.separator :: FoldMachine.encodeList finEncodingBoolBool xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [PrefixCodec.frameBits,FiniteFilter.runFrom_cons]
    change (List.cons .separator) <$> filter.runFrom .bit (b::PrefixCodec.frameBits xs) = _
    rw [FiniteFilter.runFrom_cons]
    change (List.cons .separator) <$> ((List.cons (.data b)) <$>
      filter.runFrom .boundary (PrefixCodec.frameBits xs)) = _
    rw [ih]
    rfl

theorem run_encode (xs : Bits) :
    filter.run (PrefixCodec.frameBits xs) = some (FoldMachine.encodeList finEncodingBoolBool xs) := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    change filter.runFrom .start (true::b::PrefixCodec.frameBits xs) = _
    rw [FiniteFilter.runFrom_cons]
    change filter.runFrom .bit (b::PrefixCodec.frameBits xs) = _
    rw [FiniteFilter.runFrom_cons]
    change (List.cons (.data b)) <$> filter.runFrom .boundary (PrefixCodec.frameBits xs) = _
    rw [boundary_run]
    rfl

def framedEncoding : FinEncoding Bits where
  Γ := Bool
  encode := PrefixCodec.frameBits
  decode := PrefixCodec.bits.decode
  decode_encode := PrefixCodec.bits.decode_encode
  ΓFin := inferInstance

noncomputable def frameComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding framedEncoding id where
  tm := frameBitsComputableInPolyTime.tm
  inputAlphabet := frameBitsComputableInPolyTime.inputAlphabet
  outputAlphabet := frameBitsComputableInPolyTime.outputAlphabet
  time := frameBitsComputableInPolyTime.time
  outputsFun xs := frameBitsComputableInPolyTime.outputsFun xs

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (FoldMachine.listEncoding finEncodingBoolBool) id := by
  have hf := encodedFiniteFilterComputableInPolyTime framedEncoding
    (FoldMachine.listEncoding finEncodingBoolBool) id filter run_encode
  exact MachineComposition.comp frameComputableInPolyTime hf

end ImpDichotomy.Complexity.BooleanListEncodingMachine
