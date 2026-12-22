import ImpDichotomy.Complexity.MachinePolynomialBounds

/-! # Measuring the actual finite encoded word

The identity TM2 program is reused with its output regarded as the literal
encoding word; the checked list recoder and binary length counter then
measure that word. This does not evaluate an encoding function as a machine
instruction.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

noncomputable def encodingWordComputableInPolyTime {A : Type} (e : FinEncoding A) :
    TM2ComputableInPolyTime e (listEncoding e.Γ) e.encode := by
  let h := idComputableInPolyTime e
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun a := h.outputsFun a
  }

noncomputable def encodingSizeComputableInPolyTime {A : Type} (e : FinEncoding A) :
    TM2ComputableInPolyTime e finEncodingNatBool (fun a => (e.encode a).length) := by
  letI := e.ΓFin
  have hw := MachineComposition.comp (encodingWordComputableInPolyTime e)
    (CertificateListMachine.computableInPolyTime (D := e.Γ))
  have h := MachineComposition.comp hw (ListLengthMachine.computableInPolyTime (singletonEncoding e.Γ))
  simpa only [Function.comp_def,id_eq] using h

end ImpDichotomy.Complexity
