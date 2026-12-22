import ImpDichotomy.Complexity.MachinePrefixUnit
import ImpDichotomy.Complexity.MachineListMap
import ImpDichotomy.Complexity.MachineListMapContext
import ImpDichotomy.Complexity.MachineConstantWord
import ImpDichotomy.Complexity.MachineFraming

/-! # Composing actual polynomial-time binary prefix writers

Products concatenate the two checked source words. Lists use the actual
list-map compiler to prepend a true marker to each emitted element word,
then erase internal separators and append the false terminator. The list
compiler derives its prefix-size bound from the source machine itself.
-/

namespace ImpDichotomy.Complexity.PrefixEncoderMachine

open Turing Computability MachineComposition

noncomputable def appendComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding bitsEncoding bitsEncoding) bitsEncoding
      (fun pair => pair.1 ++ pair.2) :=
  encodedFilterMapComputableInPolyTime _ _ _ FoldMachine.mergeLetter false (fun pair => by
    exact FoldMachine.merge_encode pair.1 pair.2)

def flattenLetter : FoldMachine.ListSymbol Bool → Option Bool
  | .data bit => some bit
  | .separator => none

theorem flatten_encode (words : List Bits) :
    (FoldMachine.encodeList bitsEncoding words).filterMap flattenLetter = words.flatten := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    rw [FoldMachine.encodeList_cons, List.filterMap_append]
    change ((word.map .data).filterMap flattenLetter) ++
      (FoldMachine.encodeList bitsEncoding words).filterMap flattenLetter = _
    rw [ih]
    simp [List.filterMap_map, Function.comp_def, flattenLetter]

noncomputable def flattenComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.listEncoding bitsEncoding) bitsEncoding List.flatten :=
  encodedFilterMapComputableInPolyTime _ _ _ flattenLetter false flatten_encode

noncomputable def productComputableInPolyTime {A B : Type} (ea : FinEncoding A) (eb : FinEncoding B)
    (C : PrefixCodec A) (D : PrefixCodec B)
    (ha : TM2ComputableInPolyTime ea bitsEncoding C.encode)
    (hb : TM2ComputableInPolyTime eb bitsEncoding D.encode) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea eb) bitsEncoding (C.prod D).encode := by
  have hl := MachineComposition.comp (productFirstTotalComputableInPolyTime ea eb) ha
  have hr := MachineComposition.comp (productSecondTotalComputableInPolyTime ea eb) hb
  have h := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr)
    appendComputableInPolyTime
  simpa only [Function.comp_def, PrefixCodec.prod] using h

theorem list_format {A : Type} (C : PrefixCodec A) (values : List A) :
    (values.map (fun a => true :: C.encode a)).flatten ++ [false] = (PrefixCodec.list C).encode values := by
  induction values with
  | nil => rfl
  | cons a values ih =>
    simpa only [List.map_cons, List.flatten_cons, List.cons_append, List.append_assoc,
      PrefixCodec.list, PrefixCodec.encodeList] using congrArg (fun word => true :: C.encode a ++ word) ih

noncomputable def listComputableInPolyTime {A : Type} (ea : FinEncoding A) (C : PrefixCodec A)
    (ha : TM2ComputableInPolyTime ea bitsEncoding C.encode) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding ea) bitsEncoding (PrefixCodec.list C).encode := by
  let hmarker := MachineComposition.comp ha (prependListComputableInPolyTime [true])
  let hmap := encodedListMapComputableInPolyTime ea bitsEncoding (fun a => true :: C.encode a) hmarker
  have hflatten := MachineComposition.comp hmap flattenComputableInPolyTime
  have h := MachineComposition.comp hflatten (appendFixedWordComputableInPolyTime false [false])
  simpa only [Function.comp_def, list_format] using h

noncomputable def unitComputableInPolyTime :
    TM2ComputableInPolyTime PrefixParserMachine.unitEncoding bitsEncoding PrefixCodec.unit.encode :=
  constantEncodedComputableInPolyTime PrefixParserMachine.unitEncoding bitsEncoding []

noncomputable def boolComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingBoolBool bitsEncoding PrefixCodec.bool.encode :=
  encodedMapComputableInPolyTime _ _ _ id false (fun _ => rfl)

noncomputable def bitsComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding PrefixCodec.bits.encode := frameBitsComputableInPolyTime

noncomputable def natComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingNatBool bitsEncoding PrefixCodec.nat.encode where
  tm := FramingMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 3 * Polynomial.X + 3
  outputsFun n := by
    change TM2OutputsInTime FramingMachine.computer ((encodeNat n).map id)
      (some ((PrefixCodec.frameBits (encodeNat n)).map id)) _
    simpa only [List.map_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] using FramingMachine.computer_outputs (encodeNat n)

end ImpDichotomy.Complexity.PrefixEncoderMachine
