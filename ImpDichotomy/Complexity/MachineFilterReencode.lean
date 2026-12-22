import ImpDichotomy.Complexity.MachineFilterStateMap
import ImpDichotomy.Complexity.MachineOptionValue

/-! # Encoding adapters compiled from actual finite-state filters

The source filter's optional word is unwrapped by a checked machine.
The word equation is semantic correctness on encoded values, not an
assumed runtime: all execution and size bounds come from the two programs.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

noncomputable def encodedFiniteFilterComputableInPolyTime {A B S : Type} [Fintype S]
    (ea : FinEncoding A) (eb : FinEncoding B) (f : A → B)
    (filter : FiniteFilter ea.Γ eb.Γ S)
    (hword : ∀ a, filter.run (ea.encode a) = some (eb.encode (f a))) :
    TM2ComputableInPolyTime ea eb f := by
  letI := ea.ΓFin
  letI := eb.ΓFin
  let hsource := FiniteFilterMachine.computableInPolyTime filter
  let hs : TM2ComputableInPolyTime ea (ListIndexMachine.optionEncoding (listEncoding eb.Γ))
      (fun a => filter.run (ea.encode a)) := {
    tm := hsource.tm
    inputAlphabet := hsource.inputAlphabet
    outputAlphabet := hsource.outputAlphabet
    time := hsource.time
    outputsFun a := by
      have ho := hsource.outputsFun (ea.encode a)
      cases hp : filter.run (ea.encode a) <;>
        simpa only [hp, FiniteFilterMachine.outputEncoding, ListIndexMachine.optionEncoding,
          ListIndexMachine.encodeOption, listEncoding, Option.map_none, Option.map_some] using ho
  }
  let h := MachineComposition.comp hs (optionGetDComputableInPolyTime (listEncoding eb.Γ) [])
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun a := by
      have ho := h.outputsFun a
      change TM2OutputsInTime h.tm ((ea.encode a).map h.inputAlphabet.symm)
        (some ((eb.encode (f a)).map h.outputAlphabet.symm)) _
      simpa only [Function.comp_apply, hword, Option.getD_some, listEncoding] using ho
  }

end ImpDichotomy.Complexity
