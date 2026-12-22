import ImpDichotomy.Complexity.MachineNonlinkedPrimeLearning
import ImpDichotomy.Complexity.MachineAnchoredPrimeSparseRow

/-! # Literal sparse-row output from the nonlinked prime-prefix learner

Local coordinate names are flattened with the original fixed block width.
Every learned anchored equation is converted to a sparse ordinary row.
The runtime proof includes the actual coordinate enumeration, pin writer,
component search, recursive calls, learning and row conversion.
-/

namespace ImpDichotomy.Complexity.NonlinkedPrimeEquationMachine

open Turing Computability MachineComposition Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : ℕ) [Fact p.Prime]

def number (width : ℕ) (name : PrimeCoordinatePinMachine.Name) : ℕ := name.1*width+name.2

noncomputable def numberComputableInPolyTime (width : ℕ) :
    TM2ComputableInPolyTime PrimeCoordinatePinMachine.nameEncoding finEncodingNatBool (number width) := by
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool
  have hj := productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool
  have hw := constantEncodedComputableInPolyTime PrimeCoordinatePinMachine.nameEncoding finEncodingNatBool width
  have hmul := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hw)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmul hj)
    (MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime)

def write (width : ℕ)
    (row : IndependentCoordinateMachine.Row (K := PrimeCoordinatePinMachine.Name) (F := ZMod p)) :
    IndexedPrimeEquationMachine.Equation :=
  AnchoredPrimeSparseRowMachine.write p (row.1.map (number width),row.2)

noncomputable def writeComputableInPolyTime (width : ℕ) :
    TM2ComputableInPolyTime
      (IndependentCoordinateMachine.rowEncoding (F := ZMod p) PrimeCoordinatePinMachine.nameEncoding)
      IndexedPrimeEquationMachine.equationEncoding (write p width) := by
  let en := FoldMachine.listEncoding PrimeCoordinatePinMachine.nameEncoding
  let ee := AnchoredAffineLearningMachine.equationEncoding (F := ZMod p)
  have hn := productFirstTotalComputableInPolyTime en ee
  have he := productSecondTotalComputableInPolyTime en ee
  have hcols := MachineComposition.comp hn
    (encodedListMapComputableInPolyTime PrimeCoordinatePinMachine.nameEncoding finEncodingNatBool
      (number width) (numberComputableInPolyTime width))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols he)
    (AnchoredPrimeSparseRowMachine.computableInPolyTime p)

def rowsEncoding := FoldMachine.listEncoding IndexedPrimeEquationMachine.equationEncoding
def resultEncoding := ProductMachine.encoding finEncodingBoolBool rowsEncoding

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    Bool×List IndexedPrimeEquationMachine.Equation :=
  let learned := NonlinkedPrimeLearningMachine.runAll p w hm alphabet solve raw
  (learned.1,learned.2.2.1.map (write p (LinearKernelWitnessCatalogue.blockWidth w hm)))

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (alphabet : List (ZMod p))
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) resultEncoding (run p w hm alphabet solve) := by
  let es := NonlinkedPrimeLearningMachine.stateEncoding (D := D) p
  let en := FoldMachine.listEncoding PrimeCoordinatePinMachine.nameEncoding
  let er := FoldMachine.listEncoding (IndependentCoordinateMachine.rowEncoding (F := ZMod p) PrimeCoordinatePinMachine.nameEncoding)
  let ec := ScopedInstanceMachine.encoding (D := D)
  have hall := NonlinkedPrimeLearningMachine.runAllComputableInPolyTime p w hm alphabet solve hsolve
  have hf := MachineComposition.comp hall (productFirstTotalComputableInPolyTime finEncodingBoolBool es)
  have hs := MachineComposition.comp hall (productSecondTotalComputableInPolyTime finEncodingBoolBool es)
  have ht := MachineComposition.comp hs (productSecondTotalComputableInPolyTime en (ProductMachine.encoding er ec))
  have hr := MachineComposition.comp ht (productFirstTotalComputableInPolyTime er ec)
  have hout := MachineComposition.comp hr (encodedListMapComputableInPolyTime
    (IndependentCoordinateMachine.rowEncoding (F := ZMod p) PrimeCoordinatePinMachine.nameEncoding)
    IndexedPrimeEquationMachine.equationEncoding (write p (LinearKernelWitnessCatalogue.blockWidth w hm))
    (writeComputableInPolyTime p (LinearKernelWitnessCatalogue.blockWidth w hm)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hout

private theorem anchored_holds_reindex {a b : ℕ} (hab : a=b)
    (anchor coefficients : Fin b→ZMod p) (offset : ZMod p) (values : Fin b→ZMod p) :
    (CSP.AffineLearning.AnchoredEquation.mk (fun i=>anchor (Fin.cast hab i))
      (fun i=>coefficients (Fin.cast hab i)) offset).Holds (fun i=>values (Fin.cast hab i)) ↔
      (CSP.AffineLearning.AnchoredEquation.mk anchor coefficients offset).Holds values := by
  subst b
  rfl

theorem write_canonical {n : ℕ} (width : ℕ) (names : Fin n→PrimeCoordinatePinMachine.Name)
    (anchor coefficients : Fin n→ZMod p) (offset : ZMod p) (values : ∀q : ℕ,ℕ→ZMod q) :
    (write p width (List.ofFn names,(List.ofFn anchor,(List.ofFn coefficients,offset)))).Holds values ↔
      (CSP.AffineLearning.AnchoredEquation.mk anchor coefficients offset).Holds
        (fun i=>values p (number width (names i))) := by
  rw [write,List.map_ofFn]
  have h := AnchoredPrimeSparseRowMachine.write_holds_canonical p (List.ofFn (number width ∘ names))
    (fun i=>anchor ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩)
    (fun i=>coefficients ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩) offset values
  convert h using 1 <;> simp [List.length_ofFn,List.get_ofFn,Function.comp_def,Fin.coe_cast,Fin.cast_eq_self,Fin.eta]
  exact (anchored_holds_reindex p (show (List.ofFn (number width ∘ names)).length=n from List.length_ofFn) anchor coefficients offset
    (fun i=>values p (number width (names i)))).symm

end ImpDichotomy.Complexity.NonlinkedPrimeEquationMachine
