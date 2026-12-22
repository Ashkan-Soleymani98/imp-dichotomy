import ImpDichotomy.Complexity.MachineListParser
import ImpDichotomy.Complexity.MachinePrepend

namespace ImpDichotomy.Complexity.PrefixParserMachine

open Turing Computability MachineComposition

/-- The empty alphabet honestly represents the zero-bit Unit value. -/
def unitEncoding : FinEncoding Unit where
  Γ := Empty
  encode _ := []
  decode _ := some ()
  decode_encode _ := rfl
  ΓFin := inferInstance

noncomputable def unitComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding unitEncoding) PrefixCodec.unit.parse := by
  let hmap := encodedMapComputableInPolyTime bitsEncoding (listEncoding (ResultSymbol Empty))
    (fun input : Bits => input.map (fun b => FiniteFilterMachine.Symbol.letter (ProductMachine.Symbol.right b)))
    (fun b => FiniteFilterMachine.Symbol.letter (ProductMachine.Symbol.right b)) .failure (fun _ => rfl)
  let header : List (ResultSymbol Empty) := [.success, .letter .separator]
  let h := MachineComposition.comp hmap (prependListComputableInPolyTime header)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun input := by
      have ho := h.outputsFun input
      change TM2OutputsInTime h.tm (input.map h.inputAlphabet.symm)
        (some ((encodeResult unitEncoding (PrefixCodec.unit.parse input)).map h.outputAlphabet.symm)) _
      simpa only [Function.comp_apply, listEncoding, encodeResult_some, PrefixCodec.unit,
        unitEncoding, List.map_nil, List.nil_append, header, List.cons_append, List.nil_append] using ho
  }

noncomputable def unitListComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding (FoldMachine.listEncoding unitEncoding))
      (PrefixCodec.list PrefixCodec.unit).parse :=
  ListParserMachine.computableInPolyTime unitEncoding PrefixCodec.unit unitComputableInPolyTime
    PrefixCodec.unit_exact

end ImpDichotomy.Complexity.PrefixParserMachine
