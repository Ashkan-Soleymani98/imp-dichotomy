import ImpDichotomy.Complexity.MachineBooleanListEncoding
import ImpDichotomy.Complexity.MachinePolynomialMarkers
import ImpDichotomy.Complexity.MachineUnboundedParser

/-! # Actual polynomial dimensions and stack-held numeric input contexts -/

namespace ImpDichotomy.Complexity.PolynomialContextMachine

open Turing Computability MachineComposition

noncomputable def evalOnWordComputableInPolyTime (p : Polynomial ℕ) :
    TM2ComputableInPolyTime bitsEncoding finEncodingNatBool (fun xs : Bits => p.eval xs.length) := by
  have h := MachineComposition.comp (PolynomialMarkerMachine.onWordComputableInPolyTime p)
    (ListLengthMachine.computableInPolyTime PrefixParserMachine.unitEncoding)
  simpa only [Function.comp_def,PolynomialMarkerMachine.markers_on_word_length] using h

def values (ps : List (Polynomial ℕ)) (xs : Bits) : List ℕ := ps.map (fun p => p.eval xs.length)

noncomputable def valuesComputableInPolyTime : (ps : List (Polynomial ℕ)) →
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.natListEncoding (values ps)
  | [] => constantEncodedComputableInPolyTime bitsEncoding UnboundedParserMachine.natListEncoding []
  | p::ps => by
    have hs := MachineComposition.comp (evalOnWordComputableInPolyTime p)
      (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
    have h := MachineComposition.comp (fanoutComputableInPolyTime false hs (valuesComputableInPolyTime ps))
      (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
    simpa only [Function.comp_def,values,List.map_cons,List.singleton_append] using h

def bitValue (b : Bool) : ℕ := if b then 1 else 0

noncomputable def bitValueComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingBoolBool finEncodingNatBool bitValue := by
  let h := finiteInputFunctionComputableInPolyTime finEncodingNatBool false bitValue
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun b := h.outputsFun b
  }

noncomputable def bitsComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.natListEncoding (fun xs : Bits => xs.map bitValue) := by
  have hm := encodedListMapComputableInPolyTime finEncodingBoolBool finEncodingNatBool bitValue
    bitValueComputableInPolyTime
  simpa only [Function.comp_def,id_eq] using MachineComposition.comp
    BooleanListEncodingMachine.computableInPolyTime hm

def context (ps : List (Polynomial ℕ)) (xs : Bits) : List ℕ := values ps xs ++ xs.map bitValue

noncomputable def contextComputableInPolyTime (ps : List (Polynomial ℕ)) :
    TM2ComputableInPolyTime bitsEncoding UnboundedParserMachine.natListEncoding (context ps) := by
  have h := MachineComposition.comp
    (fanoutComputableInPolyTime false (valuesComputableInPolyTime ps) bitsComputableInPolyTime)
    (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
  simpa only [Function.comp_def,context] using h

end ImpDichotomy.Complexity.PolynomialContextMachine
