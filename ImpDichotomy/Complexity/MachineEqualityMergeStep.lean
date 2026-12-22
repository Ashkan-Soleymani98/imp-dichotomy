import ImpDichotomy.Complexity.EqualityMergeData
import ImpDichotomy.Complexity.MachineVariableOption

/-!
# Actual label lookup and a complete equality-merge step

Both endpoints are looked up by checked binary-index machines. Their
values remain on stacks while a context-preserving map compares and
replaces each label. The implementation is total even for missing indices.
-/

namespace ImpDichotomy.Complexity.EqualityMergeMachine

open Turing Computability MachineComposition

noncomputable def readComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding labelEncoding finEncodingNatBool)
      finEncodingNatBool (fun pair : List ℕ × ℕ => read pair.1 pair.2) := by
  have hl := ListIndexMachine.computableInPolyTime finEncodingNatBool
  have hi := productSecondTotalComputableInPolyTime labelEncoding finEncodingNatBool
  exact MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hi)
    (variableOptionGetDComputableInPolyTime finEncodingNatBool 0)

def replaceEntry (pair : ℕ × (ℕ × ℕ)) : ℕ :=
  if pair.1 = pair.2.1 then pair.2.2 else pair.1

noncomputable def replaceEntryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool edgeEncoding)
      finEncodingNatBool replaceEntry := by
  let ein := ProductMachine.encoding finEncodingNatBool edgeEncoding
  have hv := productFirstTotalComputableInPolyTime finEncodingNatBool edgeEncoding
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool edgeEncoding
  have hx := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hy := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hx)
    natEqualityComputableInPolyTime
  simpa only [Function.comp_def, replaceEntry, ein, edgeEncoding, decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime ein finEncodingNatBool .separator heq hy hv

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding edgeEncoding labelEncoding) labelEncoding step := by
  let ein := ProductMachine.encoding edgeEncoding labelEncoding
  have he := productFirstTotalComputableInPolyTime edgeEncoding labelEncoding
  have hl := productSecondTotalComputableInPolyTime edgeEncoding labelEncoding
  have hx := MachineComposition.comp he (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hy := MachineComposition.comp he (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have ha := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hx)
    readComputableInPolyTime
  have hb := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hy)
    readComputableInPolyTime
  have hc := fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hc
  have hm := encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingNatBool edgeEncoding
    replaceEntry replaceEntryComputableInPolyTime
  simpa only [Function.comp_def, step, merge, replaceEntry, ein, List.map_map] using MachineComposition.comp harg hm

end ImpDichotomy.Complexity.EqualityMergeMachine
