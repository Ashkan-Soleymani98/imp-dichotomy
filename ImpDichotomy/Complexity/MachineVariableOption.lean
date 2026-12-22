import ImpDichotomy.Complexity.MachineOptionSome
import ImpDichotomy.Complexity.MachineConditional
import ImpDichotomy.Complexity.MachineOptionValue

/-! # Actual optional-value extraction with a stack-held variable fallback -/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

def variableOptionGetD {A : Type} (pair : Option A × A) : A := pair.1.getD pair.2

noncomputable def variableOptionGetDComputableInPolyTime {A : Type} (ea : FinEncoding A) (dummy : A) :
    TM2ComputableInPolyTime (ProductMachine.encoding (ListIndexMachine.optionEncoding ea) ea)
      ea variableOptionGetD := by
  let eo := ListIndexMachine.optionEncoding ea
  let ein := ProductMachine.encoding eo ea
  have ho := productFirstTotalComputableInPolyTime eo ea
  have hd := productSecondTotalComputableInPolyTime eo ea
  have hs := MachineComposition.comp ho (optionIsSomeComputableInPolyTime ea)
  have hv := MachineComposition.comp ho (optionGetDComputableInPolyTime ea dummy)
  have h := ConditionalMachine.branchComputableInPolyTime ein ea .separator hs hv hd
  have heq : (fun pair : Option A × A => if pair.1.isSome then pair.1.getD dummy else pair.2) =
      variableOptionGetD := by
    funext pair
    rcases pair with ⟨option, fallback⟩
    cases option <;> rfl
  simpa only [Function.comp_def, heq, ein, eo] using h

end ImpDichotomy.Complexity
