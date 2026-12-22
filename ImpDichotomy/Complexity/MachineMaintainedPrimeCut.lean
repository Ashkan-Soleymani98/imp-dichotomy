import ImpDichotomy.Complexity.MaintainedPrimeLearningCorrectness

/-!
# Actual nonzero-coefficient guard and global sparse learned-cut output

An empty wrong-prime slice can produce `0 = 1`. Its zero coefficient word
fails this guard. No caller may infer global rejection merely from such a
slice. The returned sparse equation is eligible only with a genuinely
nonzero parameter coefficient and a successful actual dual transport.
-/

namespace ImpDichotomy.Complexity.MaintainedPrimeCutMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : ℕ) [Fact p.Prime]

abbrev Context := MaintainedPrimeLearningMachine.Context (D := D)
abbrev contextEncoding := MaintainedPrimeLearningMachine.contextEncoding (D := D)

noncomputable def hasNonzero (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) : Bool :=
  !((MaintainedPrimeLearningMachine.learned p w hm alphabet solve context).2.1.all (fun c=>decide (c=0)))

noncomputable def hasNonzeroComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) finEncodingBoolBool (hasNonzero p w hm alphabet solve) := by
  let ev := FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p)
  let er := ProductMachine.encoding ev (singletonEncoding (ZMod p))
  have hl := MaintainedPrimeLearningMachine.learnedComputableInPolyTime p w hm alphabet solve hsolve
  have ht := MachineComposition.comp hl (productSecondTotalComputableInPolyTime ev er)
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime ev (singletonEncoding (ZMod p)))
  have hz := finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (fun c : ZMod p=>decide (c=0))
  have hmapped := MachineComposition.comp hc (encodedListMapComputableInPolyTime (singletonEncoding (ZMod p)) finEncodingBoolBool
    (fun c : ZMod p=>decide (c=0)) hz)
  have hall := MachineComposition.comp hmapped BooleanListMachine.allComputableInPolyTime
  simpa only [Function.comp_def,List.all_map] using MachineComposition.comp hall booleanNotComputableInPolyTime

theorem hasNonzero_eq_true_iff (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) :
    hasNonzero p w hm alphabet solve context=true ↔
      ∃c∈(MaintainedPrimeLearningMachine.learned p w hm alphabet solve context).2.1,c≠0 := by
  simp only [hasNonzero,Bool.not_eq_true',List.all_eq_false,decide_eq_true_eq]

noncomputable def sparse (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) : Bool×IndexedPrimeEquationMachine.Equation :=
  AffineSparseEquationMachine.write p (ActiveLinearCoordinateMachine.columns w hm p context.1.2,
    MaintainedPrimeLearningMachine.transportInput p w hm alphabet solve context)

noncomputable def sparseComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) AffineSparseEquationMachine.resultEncoding (sparse p w hm alphabet solve) := by
  have href := productFirstTotalComputableInPolyTime (MaintainedLinearChartMachine.referenceEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D))
  have hraw := MachineComposition.comp href (productSecondTotalComputableInPolyTime MaintainedLinearChartMachine.encoding
    (ScopedInstanceMachine.encoding (D := D)))
  have hcols := MachineComposition.comp hraw (ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols
    (MaintainedPrimeLearningMachine.transportInputComputableInPolyTime p w hm alphabet solve hsolve))
    (AffineSparseEquationMachine.computableInPolyTime p)

noncomputable def candidate (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (context : Context (D := D)) : Bool×IndexedPrimeEquationMachine.Equation :=
  (hasNonzero p w hm alphabet solve context && (sparse p w hm alphabet solve context).1,
    (sparse p w hm alphabet solve context).2)

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) AffineSparseEquationMachine.resultEncoding (candidate p w hm alphabet solve) := by
  have hs := sparseComputableInPolyTime p w hm alphabet solve hsolve
  have hflag := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool IndexedPrimeEquationMachine.equationEncoding)
  have heq := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool IndexedPrimeEquationMachine.equationEncoding)
  have hok := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (hasNonzeroComputableInPolyTime p w hm alphabet solve hsolve) hflag) BooleanListMachine.andComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hok heq

end ImpDichotomy.Complexity.MaintainedPrimeCutMachine
