import ImpDichotomy.Complexity.MachineNonlinkedPrimeEquations
import ImpDichotomy.Complexity.MachineEncodedFiniteFamily

/-! # Actual all-prime nonlinked image-equation output

The prime palette belongs to the fixed algebra. Every per-prime prefix
program runs on the actual current input; their sparse rows are flattened
without renumbering. An independent empty-pin query supplies the image's
nonemptiness bit, including when the prime palette is empty.
-/

namespace ImpDichotomy.Complexity.NonlinkedImageEquationMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Row := IndexedPrimeEquationMachine.Equation
abbrev rowsEncoding := NonlinkedPrimeEquationMachine.rowsEncoding
abbrev resultEncoding := NonlinkedPrimeEquationMachine.resultEncoding

noncomputable def primeRows (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (q : primePalette w hm) :
    ScopedInstanceMachine.Data (D := D)→List Row := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact fun raw=>(NonlinkedPrimeEquationMachine.run q.val w hm
    (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve raw).2

noncomputable def primeRowsComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve)
    (q : primePalette w hm) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) rowsEncoding (primeRows w hm solve q) := by
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  exact MachineComposition.comp (NonlinkedPrimeEquationMachine.computableInPolyTime q.val w hm
    (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve hsolve)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool rowsEncoding)

noncomputable def functions (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) :=
  (primePalette w hm).attach.toList.map (primeRows w hm solve)

noncomputable def batches (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : List (List Row) :=
  EncodedFiniteFamilyMachine.run (functions w hm solve) raw

noncomputable def batchesComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (FoldMachine.listEncoding rowsEncoding)
      (batches w hm solve) := by
  have hfs : ∀f∈functions w hm solve,Nonempty (TM2ComputableInPolyTime
      (ScopedInstanceMachine.encoding (D := D)) rowsEncoding f) := by
    intro f hf
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨primeRowsComputableInPolyTime w hm solve hsolve q⟩
  exact EncodedFiniteFamilyMachine.computableInPolyTime _ _ ProductMachine.Symbol.separator
    (functions w hm solve) (fun f hf=>Classical.choice (hfs f hf))

noncomputable def rows (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : List Row :=
  (batches w hm solve raw).flatten

noncomputable def rowsComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) rowsEncoding (rows w hm solve) :=
  MachineComposition.comp (batchesComputableInPolyTime w hm solve hsolve)
    (ListFlattenMachine.computableInPolyTime IndexedPrimeEquationMachine.equationEncoding)

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Bool×List Row :=
  (NonlinkedPartialCoordinateMachine.query w hm solve ([],raw),rows w hm solve raw)

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) resultEncoding (run w hm solve) := by
  let er := ScopedInstanceMachine.encoding (D := D)
  have hnil := constantEncodedComputableInPolyTime er PartialCoordinatePinMachine.pinsEncoding
    ([] : List PartialCoordinatePinMachine.Pin)
  have hflag := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnil
    (idComputableInPolyTime er)) (NonlinkedPartialCoordinateMachine.computableInPolyTime w hm solve hsolve)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hflag (rowsComputableInPolyTime w hm solve hsolve)

theorem mem_rows_iff (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) (row : Row) :
    row∈rows w hm solve raw ↔ ∃q : primePalette w hm,row∈primeRows w hm solve q raw := by
  simp only [rows,List.mem_flatten,batches,functions,EncodedFiniteFamilyMachine.run,List.map_map,
    Function.comp_def,List.mem_map,Finset.mem_toList,Finset.mem_attach,true_and]
  constructor
  · rintro ⟨batch,⟨q,rfl⟩,hr⟩
    exact ⟨q,hr⟩
  · rintro ⟨q,hr⟩
    exact ⟨primeRows w hm solve q raw,⟨q,rfl⟩,hr⟩

end ImpDichotomy.Complexity.NonlinkedImageEquationMachine
