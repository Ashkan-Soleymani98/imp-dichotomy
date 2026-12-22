import ImpDichotomy.Complexity.MachinePinSubstitution

/-! # Actual stack-context shifting of all indices in raw syntax -/

namespace ImpDichotomy.Complexity.IndexShiftMachine

open Turing Computability MachineComposition

def indices (pair : List ℕ × ℕ) : List ℕ := pair.1.map (fun i => pair.2 + i)

noncomputable def indicesComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.natListEncoding finEncodingNatBool)
      UnboundedParserMachine.natListEncoding indices := by
  have hadd := MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime
  have hswap := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool finEncodingNatBool) hadd
  simpa only [indices, Function.comp_def, id_eq, Prod.swap] using
    encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingNatBool finEncodingNatBool
      (fun pair : ℕ × ℕ => pair.2 + pair.1) hswap

def constraint (pair : BinaryInput.Unbounded.ConstraintData × ℕ) : BinaryInput.Unbounded.ConstraintData :=
  (pair.1.1, indices (pair.1.2, pair.2))

noncomputable def constraintComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.constraintEncoding finEncodingNatBool)
      UnboundedParserMachine.constraintEncoding constraint := by
  have hc := productFirstTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding finEncodingNatBool
  have hn := productSecondTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding finEncodingNatBool
  have hr := MachineComposition.comp hc
    (productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have hs := MachineComposition.comp hc
    (productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hn)
    indicesComputableInPolyTime
  simpa only [Function.comp_def, constraint] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hm

def constraints (pair : List BinaryInput.Unbounded.ConstraintData × ℕ) : List BinaryInput.Unbounded.ConstraintData :=
  pair.1.map (fun c => constraint (c, pair.2))

noncomputable def constraintsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding finEncodingNatBool)
      UnboundedParserMachine.constraintListEncoding constraints :=
  encodedListMapWithContextComputableInPolyTime UnboundedParserMachine.constraintEncoding
    UnboundedParserMachine.constraintEncoding finEncodingNatBool constraint constraintComputableInPolyTime

def term (pair : BinaryInput.Unbounded.TermData × ℕ) : BinaryInput.Unbounded.TermData :=
  (pair.1.1, indices (pair.1.2, pair.2))

noncomputable def termComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.termEncoding finEncodingNatBool)
      UnboundedParserMachine.termEncoding term := by
  have ht := productFirstTotalComputableInPolyTime UnboundedParserMachine.termEncoding finEncodingNatBool
  have hn := productSecondTotalComputableInPolyTime UnboundedParserMachine.termEncoding finEncodingNatBool
  have hc := MachineComposition.comp ht
    (productFirstTotalComputableInPolyTime RawFractionMachine.encoding UnboundedParserMachine.natListEncoding)
  have hf := MachineComposition.comp ht
    (productSecondTotalComputableInPolyTime RawFractionMachine.encoding UnboundedParserMachine.natListEncoding)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hn)
    indicesComputableInPolyTime
  simpa only [Function.comp_def, term] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hm

def terms (pair : List BinaryInput.Unbounded.TermData × ℕ) : List BinaryInput.Unbounded.TermData :=
  pair.1.map (fun t => term (t, pair.2))

noncomputable def termsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.termListEncoding finEncodingNatBool)
      UnboundedParserMachine.termListEncoding terms :=
  encodedListMapWithContextComputableInPolyTime UnboundedParserMachine.termEncoding
    UnboundedParserMachine.termEncoding finEncodingNatBool term termComputableInPolyTime

end ImpDichotomy.Complexity.IndexShiftMachine
