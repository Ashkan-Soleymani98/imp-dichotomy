import ImpDichotomy.Complexity.MachineBooleanLists
import ImpDichotomy.Complexity.MachineIndexedPolynomial

/-!
# Machine-certified binary natural equality

Both strict comparisons use the checked borrow machine, and actual pairing
and Boolean machines combine the results. No numeric-value-sized loop occurs.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

noncomputable def natEqualityComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool) finEncodingBoolBool
      (fun pair : ℕ × ℕ => decide (pair.1 = pair.2)) := by
  have hlt := MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime
  have hgt := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool finEncodingNatBool) hlt
  have hnlt := MachineComposition.comp hlt booleanNotComputableInPolyTime
  have hngt := MachineComposition.comp hgt booleanNotComputableInPolyTime
  have hpair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hnlt hngt
  have h := MachineComposition.comp hpair BooleanListMachine.andComputableInPolyTime
  have heq : (fun pair : ℕ × ℕ => (!decide (pair.1 < pair.2)) && (!decide (pair.2 < pair.1))) =
      (fun pair : ℕ × ℕ => decide (pair.1 = pair.2)) := by
    funext pair
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  simpa only [Function.comp_def, id_eq, Prod.swap, heq] using h

end ImpDichotomy.Complexity
