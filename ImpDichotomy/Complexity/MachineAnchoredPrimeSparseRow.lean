import ImpDichotomy.Complexity.MachinePrimeSparseRow
import ImpDichotomy.Complexity.MachineFiniteFieldDot

/-!
# Actual named anchored equation to ordinary sparse prime row

The right side is `offset + dot(coefficients, anchor)`. The checked field-word
dot program pads missing anchor entries by zero. Original binary column
names and the coefficient word pass directly to the sparse writer. On
canonical equal-width inputs the emitted equation is exactly the original
anchored equation; arbitrary raw words still have a total polynomial bound.
-/

namespace ImpDichotomy.Complexity.AnchoredPrimeSparseRowMachine

open Turing Computability MachineComposition IndexedPrimeEquationMachine

variable (p : ℕ) [Fact p.Prime]

abbrev EquationData := List (ZMod p)×(List (ZMod p)×ZMod p)
abbrev Input := List ℕ×EquationData p
abbrev scalarEncoding := singletonEncoding (ZMod p)
abbrev vectorEncoding := FoldMachine.listEncoding (scalarEncoding p)
def equationEncoding := AnchoredAffineLearningMachine.equationEncoding (F := ZMod p)
def encoding := ProductMachine.encoding UnboundedParserMachine.natListEncoding (equationEncoding p)

def rhs (data : EquationData p) : ZMod p := data.2.2+FiniteFieldDotMachine.dot (data.2.1,data.1)

noncomputable def rhsComputableInPolyTime :
    TM2ComputableInPolyTime (equationEncoding p) (scalarEncoding p) (rhs p) := by
  let et := ProductMachine.encoding (vectorEncoding p) (scalarEncoding p)
  have ha := productFirstTotalComputableInPolyTime (vectorEncoding p) et
  have ht := productSecondTotalComputableInPolyTime (vectorEncoding p) et
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (vectorEncoding p) (scalarEncoding p))
  have hb := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (vectorEncoding p) (scalarEncoding p))
  have hd := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc ha)
    (FiniteFieldDotMachine.computableInPolyTime (F := ZMod p))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hd)
    (FiniteEncodedFunctionMachine.computableInPolyTime
      (ProductMachine.encoding (scalarEncoding p) (scalarEncoding p)) (scalarEncoding p)
      (0 : ZMod p) 0 (fun pair : ZMod p×ZMod p=>pair.1+pair.2))

def ordinaryRow (data : EquationData p) : FiniteFieldRowMachine.RowData (ZMod p) := (rhs p data,data.2.1)

noncomputable def ordinaryRowComputableInPolyTime :
    TM2ComputableInPolyTime (equationEncoding p) (FiniteFieldRowMachine.rowEncoding (F := ZMod p)) (ordinaryRow p) := by
  let et := ProductMachine.encoding (vectorEncoding p) (scalarEncoding p)
  have ht := productSecondTotalComputableInPolyTime (vectorEncoding p) et
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (vectorEncoding p) (scalarEncoding p))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator (rhsComputableInPolyTime p) hc

def write (input : Input p) : Equation := PrimeSparseRowMachine.write p (input.1,ordinaryRow p input.2)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding p) IndexedPrimeEquationMachine.equationEncoding (write p) := by
  have hn := productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding (equationEncoding p)
  have he := productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding (equationEncoding p)
  have hr := MachineComposition.comp he (ordinaryRowComputableInPolyTime p)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hr)
    (PrimeSparseRowMachine.computableInPolyTime p)

theorem rhs_canonical {n : ℕ} (anchor coefficients : Fin n→ZMod p) (offset : ZMod p) :
    rhs p (List.ofFn anchor,(List.ofFn coefficients,offset))=
      offset+AffineEquationTransport.dot coefficients anchor := by
  rw [rhs,FiniteFieldDotMachine.dot_ofFn]

theorem ordinaryRow_canonical {n : ℕ} (anchor coefficients : Fin n→ZMod p) (offset : ZMod p) :
    ordinaryRow p (List.ofFn anchor,(List.ofFn coefficients,offset))=
      FiniteFieldRowMachine.canonical (offset+AffineEquationTransport.dot coefficients anchor,coefficients) := by
  rw [ordinaryRow,rhs_canonical]
  rfl

theorem write_canonical (columns : List ℕ) (anchor coefficients : Fin columns.length→ZMod p) (offset : ZMod p) :
    write p (columns,(List.ofFn anchor,(List.ofFn coefficients,offset)))=
      (p,((offset+AffineEquationTransport.dot coefficients anchor).val,
        List.ofFn (fun i=>(columns.get i,(coefficients i).val)))) := by
  rw [write,ordinaryRow_canonical]
  exact PrimeSparseRowMachine.write_canonical p columns _ coefficients

theorem vectorEquation_write_canonical (columns : List ℕ) (hn : columns.Nodup)
    (anchor coefficients : Fin columns.length→ZMod p) (offset : ZMod p) :
    PrimeSparseMatrixMachine.vectorEquation p columns
      (write p (columns,(List.ofFn anchor,(List.ofFn coefficients,offset))))=
        (offset+AffineEquationTransport.dot coefficients anchor,coefficients) := by
  rw [write,ordinaryRow_canonical]
  exact PrimeSparseRowMachine.vectorEquation_write_canonical p columns hn _ coefficients

theorem write_encoded_length_le (input : Input p) :
    (IndexedPrimeEquationMachine.equationEncoding.encode (write p input)).length ≤
      AffineSparseEquationMachine.rowBudget p input.1 :=
  PrimeSparseRowMachine.write_encoded_length_le p (input.1,ordinaryRow p input.2)

theorem write_holds_canonical (columns : List ℕ) (anchor coefficients : Fin columns.length→ZMod p)
    (offset : ZMod p) (values : ∀q : ℕ,ℕ→ZMod q) :
    (write p (columns,(List.ofFn anchor,(List.ofFn coefficients,offset)))).Holds values ↔
      (CSP.AffineLearning.AnchoredEquation.mk anchor coefficients offset).Holds
        (fun i=>values p (columns.get i)) := by
  rw [write_canonical,AffineSparseEquationMachine.sparse_holds_iff]
  simp only [CSP.AffineLearning.AnchoredEquation.Holds,mul_sub,Finset.sum_sub_distrib]
  change AffineEquationTransport.dot coefficients (fun i=>values p (columns.get i))=
      offset+AffineEquationTransport.dot coefficients anchor ↔
    AffineEquationTransport.dot coefficients (fun i=>values p (columns.get i))-
      AffineEquationTransport.dot coefficients anchor=offset
  constructor <;> intro h <;> linear_combination h

end ImpDichotomy.Complexity.AnchoredPrimeSparseRowMachine
