import ImpDichotomy.Complexity.UnboundedInputValidation
import ImpDichotomy.Complexity.MachineInternalVerifier

/-!
# Actual machines for variable bounds and degree validation

Variable bounds are checked by binary comparison with the input declaration
count. A uniform list map retains that count on a stack. Degree is checked
by an actual binary length counter and comparison with the fixed parameter.
No numeric bound or variable count is kept as unbounded finite control.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace TermValidationMachine

def boundsCheck (pair : List ℕ × ℕ) : Bool := pair.1.all (fun i => decide (i < pair.2))

theorem boundsCheck_eq_true_iff (pair : List ℕ × ℕ) :
    boundsCheck pair = true ↔ ∀ i ∈ pair.1, i < pair.2 := by
  simp only [boundsCheck, List.all_eq_true, decide_eq_true_eq]

noncomputable def boundsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding finEncodingNatBool) finEncodingNatBool)
      finEncodingBoolBool boundsCheck := by
  have hlt := MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime
  have hm := encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingBoolBool finEncodingNatBool
    (fun pair : ℕ × ℕ => decide (pair.1 < pair.2)) hlt
  simpa only [Function.comp_def, boundsCheck, List.all_map, id_eq] using
    MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

noncomputable def natLessEqualComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool) finEncodingBoolBool
      (fun pair : ℕ × ℕ => decide (pair.1 ≤ pair.2)) := by
  have hlt := MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime
  have hgt := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool finEncodingNatBool) hlt
  have h := MachineComposition.comp hgt booleanNotComputableInPolyTime
  have heq : (fun pair : ℕ × ℕ => !decide (pair.2 < pair.1)) =
      (fun pair : ℕ × ℕ => decide (pair.1 ≤ pair.2)) := by
    funext pair
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  simpa only [Function.comp_def, id_eq, Prod.swap, heq] using h

def termCheck (d : ℕ) (pair : BinaryInput.Unbounded.TermData × ℕ) : Bool :=
  decide (pair.1.2.length ≤ d) && boundsCheck (pair.1.2, pair.2)

theorem termCheck_eq_true_iff (d : ℕ) (pair : BinaryInput.Unbounded.TermData × ℕ) :
    termCheck d pair = true ↔ BinaryInput.Unbounded.TermValid pair.2 d pair.1 := by
  simp only [termCheck, Bool.and_eq_true, decide_eq_true_eq, boundsCheck_eq_true_iff,
    BinaryInput.Unbounded.TermValid]

noncomputable def termComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding IndexedPolynomialMachine.termEncoding finEncodingNatBool)
      finEncodingBoolBool (termCheck d) := by
  let eT := IndexedPolynomialMachine.termEncoding
  let eIn := ProductMachine.encoding eT finEncodingNatBool
  have ht := productFirstTotalComputableInPolyTime eT finEncodingNatBool
  have hn := productSecondTotalComputableInPolyTime eT finEncodingNatBool
  have hf := MachineComposition.comp ht (productSecondTotalComputableInPolyTime RawFractionMachine.encoding
    (FoldMachine.listEncoding finEncodingNatBool))
  have hb := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hn)
    boundsComputableInPolyTime
  have hl := MachineComposition.comp hf (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hd := constantEncodedComputableInPolyTime eIn finEncodingNatBool d
  have hdegree := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hd)
    natLessEqualComputableInPolyTime
  simpa only [Function.comp_def, termCheck, eIn, eT] using
    MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdegree hb)
      BooleanListMachine.andComputableInPolyTime

def termsCheck (d : ℕ) (pair : List BinaryInput.Unbounded.TermData × ℕ) : Bool :=
  pair.1.all (fun t => termCheck d (t, pair.2))

theorem termsCheck_eq_true_iff (d : ℕ) (pair : List BinaryInput.Unbounded.TermData × ℕ) :
    termsCheck d pair = true ↔ ∀ t ∈ pair.1, BinaryInput.Unbounded.TermValid pair.2 d t := by
  simp only [termsCheck, List.all_eq_true, termCheck_eq_true_iff]

noncomputable def termsComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (FoldMachine.listEncoding IndexedPolynomialMachine.termEncoding) finEncodingNatBool)
      finEncodingBoolBool (termsCheck d) := by
  have hm := encodedListMapWithContextComputableInPolyTime IndexedPolynomialMachine.termEncoding finEncodingBoolBool
    finEncodingNatBool (termCheck d) (termComputableInPolyTime d)
  simpa only [Function.comp_def, termsCheck, List.all_map, id_eq] using
    MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

end TermValidationMachine

end ImpDichotomy.Complexity
