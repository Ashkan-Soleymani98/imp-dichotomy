import ImpDichotomy.Complexity.MachinePrefixEncoder
import ImpDichotomy.Complexity.MachineRawFractionArithmetic
import ImpDichotomy.Complexity.MachineFiniteData
import ImpDichotomy.Complexity.MachineFilterReencode

/-! # Writing the exact predecessor-magnitude integer prefix code

The arithmetic input representation uses a sign and absolute magnitude.
The actual binary subtraction machine computes natAbs minus the sign bit,
which is precisely the predecessor payload of a negative integer. The sign
is retained by a finite automaton. All numbers remain binary stack words.
-/

namespace ImpDichotomy.Complexity.PrefixEncoderMachine

open Turing Computability MachineComposition

namespace IntEncoder

def dropSignFilter : FiniteFilter Bool Bool Bool where
  start := false
  step seen bit := (true, if seen then some bit else none)
  accept _ := true

theorem from_seen (bits : Bits) : dropSignFilter.runFrom true bits = some bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    rw [FiniteFilter.runFrom_cons]
    change List.cons bit <$> dropSignFilter.runFrom true bits = some (bit :: bits)
    rw [ih]
    rfl

theorem dropSign_run (z : ℤ) :
    dropSignFilter.run (IntMagnitudeMachine.encode z) = some (encodeNat z.natAbs) := by
  change dropSignFilter.runFrom false (IntMagnitudeMachine.negative z :: encodeNat z.natAbs) = _
  rw [FiniteFilter.runFrom_cons]
  change (fun word => word) <$> dropSignFilter.runFrom true (encodeNat z.natAbs) = _
  rw [from_seen]
  rfl

noncomputable def magnitudeComputableInPolyTime :
    TM2ComputableInPolyTime IntMagnitudeMachine.encoding finEncodingNatBool Int.natAbs :=
  encodedFiniteFilterComputableInPolyTime _ _ Int.natAbs dropSignFilter dropSign_run

def signAutomaton : FiniteAutomaton Bool Bool (Option Bool) where
  start := none
  step state bit := match state with | none => some bit | some b => some b
  finish state := state.getD false

theorem sign_fold_some (bits : Bits) (bit : Bool) :
    bits.foldl signAutomaton.step (some bit) = some bit := by
  induction bits with
  | nil => rfl
  | cons b bits ih => exact ih

theorem sign_run (z : ℤ) : signAutomaton.run (IntMagnitudeMachine.encode z) = IntMagnitudeMachine.negative z := by
  change ((encodeNat z.natAbs).foldl signAutomaton.step (some (IntMagnitudeMachine.negative z))).getD false = _
  rw [sign_fold_some]
  rfl

noncomputable def signComputableInPolyTime :
    TM2ComputableInPolyTime IntMagnitudeMachine.encoding finEncodingBoolBool IntMagnitudeMachine.negative where
  tm := FiniteAutomatonMachine.computer signAutomaton
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun z := by
    have h := FiniteAutomatonMachine.computer_outputs signAutomaton (IntMagnitudeMachine.encode z)
    change TM2OutputsInTime (FiniteAutomatonMachine.computer signAutomaton)
      ((IntMagnitudeMachine.encode z).map id) (some ([IntMagnitudeMachine.negative z].map id)) _
    simpa only [List.map_id, sign_run, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h

noncomputable def signWordComputableInPolyTime :
    TM2ComputableInPolyTime IntMagnitudeMachine.encoding bitsEncoding (fun z => [IntMagnitudeMachine.negative z]) where
  tm := signComputableInPolyTime.tm
  inputAlphabet := signComputableInPolyTime.inputAlphabet
  outputAlphabet := signComputableInPolyTime.outputAlphabet
  time := signComputableInPolyTime.time
  outputsFun z := signComputableInPolyTime.outputsFun z

noncomputable def boolNatComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingBoolBool finEncodingNatBool (fun bit : Bool => if bit then 1 else 0) := by
  let h := finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun bit : Bool => if bit then 1 else 0)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun bit := h.outputsFun bit
  }

def payload (z : ℤ) : ℕ := z.natAbs - (if IntMagnitudeMachine.negative z then 1 else 0)

noncomputable def payloadComputableInPolyTime :
    TM2ComputableInPolyTime IntMagnitudeMachine.encoding finEncodingNatBool payload := by
  let hsign := MachineComposition.comp signComputableInPolyTime boolNatComputableInPolyTime
  let hpair := fanoutComputableInPolyTime false magnitudeComputableInPolyTime hsign
  let hinput := MachineComposition.comp hpair RawFractionMachine.natPairAdapter
  simpa only [Function.comp_def, payload, id_eq] using MachineComposition.comp hinput natSubtractionComputableInPolyTime

end IntEncoder

noncomputable def intComputableInPolyTime :
    TM2ComputableInPolyTime IntMagnitudeMachine.encoding bitsEncoding PrefixCodec.int.encode := by
  have hpayload := MachineComposition.comp IntEncoder.payloadComputableInPolyTime natComputableInPolyTime
  have hwords := fanoutComputableInPolyTime false IntEncoder.signWordComputableInPolyTime hpayload
  have h := MachineComposition.comp hwords appendComputableInPolyTime
  have heq : (fun z : ℤ => [IntMagnitudeMachine.negative z] ++ PrefixCodec.nat.encode (IntEncoder.payload z)) =
      PrefixCodec.int.encode := by
    funext z
    cases z <;> simp [IntEncoder.payload, IntMagnitudeMachine.negative, PrefixCodec.int]
  simpa only [Function.comp_def, heq] using h

noncomputable def coefficientComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding bitsEncoding BinaryInput.rationalCodec.encode := by
  have hn := MachineComposition.comp RawFractionMachine.numeratorComputableInPolyTime intComputableInPolyTime
  have hd := MachineComposition.comp RawFractionMachine.denominatorComputableInPolyTime natComputableInPolyTime
  have hp := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hd
  have h := MachineComposition.comp hp appendComputableInPolyTime
  change TM2ComputableInPolyTime _ _
    (fun c : RationalCoefficient => PrefixCodec.int.encode c.numerator ++ PrefixCodec.nat.encode c.denominator) at h
  exact h

end ImpDichotomy.Complexity.PrefixEncoderMachine
