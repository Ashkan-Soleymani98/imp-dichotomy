import ImpDichotomy.Complexity.MaintainedSparseCutSizes

/-!
# Actual direct prime-field dense-to-sparse row writer

Independent-prefix learning already has field coefficients, so it needs no
dual-system solve. The writer copies every original binary column name,
emits finite-field residues, and pads missing coefficients by zero. Its
output size depends on the column word alone, even on malformed input.
-/

namespace ImpDichotomy.Complexity.PrimeSparseRowMachine

open Turing Computability MachineComposition IndexedPrimeEquationMachine

variable (p : ℕ) [Fact p.Prime]

abbrev Input := List ℕ×FiniteFieldRowMachine.RowData (ZMod p)
def encoding := ProductMachine.encoding UnboundedParserMachine.natListEncoding
  (FiniteFieldRowMachine.rowEncoding (F := ZMod p))

def write (input : Input p) : Equation :=
  (p,(input.2.1.val,AffineSparseEquationMachine.terms p (input.1,input.2.2)))

noncomputable def computableInPolyTime : TM2ComputableInPolyTime (encoding p) equationEncoding (write p) := by
  let ev := AffineSparseEquationMachine.vectorEncoding p
  let er := FiniteFieldRowMachine.rowEncoding (F := ZMod p)
  have hc := productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding er
  have hr := productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding er
  have hb := MachineComposition.comp hr (productFirstTotalComputableInPolyTime (singletonEncoding (ZMod p)) ev)
  have hn := MachineComposition.comp hb
    (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun a : ZMod p=>a.val))
  have ha := MachineComposition.comp hr (productSecondTotalComputableInPolyTime (singletonEncoding (ZMod p)) ev)
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc ha)
    (AffineSparseEquationMachine.termsComputableInPolyTime p)
  have hp := constantEncodedComputableInPolyTime (encoding p) finEncodingNatBool p
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn ht)

theorem write_canonical (columns : List ℕ) (rhs : ZMod p) (a : Fin columns.length→ZMod p) :
    write p (columns,FiniteFieldRowMachine.canonical (rhs,a))=
      (p,(rhs.val,List.ofFn (fun i=>(columns.get i,(a i).val)))) := by
  have ht := AffineSparseEquationMachine.terms_ofFn p columns.get a
  rw [List.ofFn_get] at ht
  exact congrArg (fun terms=>(p,(rhs.val,terms))) ht

theorem vectorEquation_write_canonical (columns : List ℕ) (hn : columns.Nodup)
    (rhs : ZMod p) (a : Fin columns.length→ZMod p) :
    PrimeSparseMatrixMachine.vectorEquation p columns
      (write p (columns,FiniteFieldRowMachine.canonical (rhs,a)))=(rhs,a) := by
  rw [write_canonical]
  exact PrimeSparseMatrixMachine.vectorEquation_of_terms p columns hn rhs a

theorem write_encoded_length_le (input : Input p) :
    (equationEncoding.encode (write p input)).length≤AffineSparseEquationMachine.rowBudget p input.1 := by
  have ht := AffineSparseEquationMachine.terms_encoded_length_le p input.1 input.2.2
  have hb : (finEncodingNatBool.encode input.2.1.val).length≤MaintainedPrimeRefreshMachine.scalarWordBound p :=
    Finset.le_sup (f := fun a : ZMod p=>(finEncodingNatBool.encode a.val).length) (Finset.mem_univ _)
  rw [write,equationEncoding,ProductMachine.encoding_length,ProductMachine.encoding_length]
  dsimp only [AffineSparseEquationMachine.rowBudget]
  omega

theorem write_holds_canonical (columns : List ℕ) (rhs : ZMod p) (a : Fin columns.length→ZMod p)
    (values : ∀q : ℕ,ℕ→ZMod q) :
    (write p (columns,FiniteFieldRowMachine.canonical (rhs,a))).Holds values ↔
      AffineEquationTransport.dot a (fun i=>values p (columns.get i))=rhs := by
  rw [write_canonical]
  exact AffineSparseEquationMachine.sparse_holds_iff p columns.get a rhs values

end ImpDichotomy.Complexity.PrimeSparseRowMachine
