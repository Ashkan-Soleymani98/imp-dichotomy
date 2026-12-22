import ImpDichotomy.Complexity.MachineContextFilter
import ImpDichotomy.Complexity.MachineNatEquality
import ImpDichotomy.Complexity.MachineListLength
import ImpDichotomy.Complexity.MachineTermValidation

/-! # Actual binary occurrence counts and monomial divisibility

Each count scans an explicit factor list. All repeated factors are retained.
No variable index or multiplicity determines a value-sized loop.
-/

namespace ImpDichotomy.Complexity.NatCountMachine

open Turing Computability MachineComposition

abbrev encoding := FoldMachine.listEncoding finEncodingNatBool

def count (pair : ℕ × List ℕ) : ℕ := (pair.2.filter (fun a => decide (a=pair.1))).length

theorem count_eq (a : ℕ) (xs : List ℕ) : count (a,xs) = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h:x=a <;> simp [count,h,← ih]

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool encoding) finEncodingNatBool count := by
  have hf := ContextFilterMachine.computableInPolyTime finEncodingNatBool finEncodingNatBool
    (fun pair : ℕ × ℕ => decide (pair.1=pair.2)) natEqualityComputableInPolyTime
  have hs := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool encoding) hf
  simpa only [Function.comp_def,count] using MachineComposition.comp hs (ListLengthMachine.computableInPolyTime finEncodingNatBool)

def countLE (pair : ℕ × (List ℕ × List ℕ)) : Bool := decide (count (pair.1,pair.2.1) ≤ count (pair.1,pair.2.2))

noncomputable def countLEComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding encoding encoding))
      finEncodingBoolBool countLE := by
  let ec := ProductMachine.encoding encoding encoding
  have ha := productFirstTotalComputableInPolyTime finEncodingNatBool ec
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool ec
  have hx := MachineComposition.comp hc (productFirstTotalComputableInPolyTime encoding encoding)
  have hy := MachineComposition.comp hc (productSecondTotalComputableInPolyTime encoding encoding)
  have hcx := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hx) computableInPolyTime
  have hcy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hy) computableInPolyTime
  simpa only [Function.comp_def,countLE,ec] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcx hcy) TermValidationMachine.natLessEqualComputableInPolyTime

def divides (pair : List ℕ × List ℕ) : Bool := pair.1.all (fun a => countLE (a,pair))

noncomputable def dividesComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding encoding encoding) finEncodingBoolBool divides := by
  let ec := ProductMachine.encoding encoding encoding
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime encoding encoding) (idComputableInPolyTime ec)
  have hm := encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingBoolBool ec countLE countLEComputableInPolyTime
  simpa only [Function.comp_def,divides,List.all_map,id_eq,ec] using MachineComposition.comp
    (MachineComposition.comp hs hm) BooleanListMachine.allComputableInPolyTime

theorem divides_eq_true (xs ys : List ℕ) : divides (xs,ys) = true ↔ ∀ a, xs.count a ≤ ys.count a := by
  simp only [divides,List.all_eq_true,countLE,decide_eq_true_eq,count_eq]
  constructor
  · intro h a
    by_cases ha:a ∈ xs
    · exact h a ha
    · simp [List.count_eq_zero.mpr ha]
  · exact fun h a _ => h a

end ImpDichotomy.Complexity.NatCountMachine
