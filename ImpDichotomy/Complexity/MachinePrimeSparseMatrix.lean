import ImpDichotomy.Complexity.MachineNatPrimeResidue
import ImpDichotomy.Complexity.MachineFiniteFieldSum
import ImpDichotomy.Complexity.FiniteFieldGaussianCorrectness
import ImpDichotomy.Complexity.LinearEquationProgram

/-!
# Actual sparse-to-dense prime-field matrix and Gaussian feasibility

Column names and natural coefficients are binary stack data. A fixed prime
block filters the equation list, sums all contributions to each declared
column, casts through the checked binary remainder program, and invokes the
checked finite-field elimination program. Repeated sparse entries are added.
-/

namespace ImpDichotomy.Complexity.PrimeSparseMatrixMachine

open Turing Computability MachineComposition IndexedPrimeEquationMachine

variable (p : ℕ) [Fact p.Prime]

def contribution (data : SparseTerm × ℕ) : ZMod p := if data.1.1=data.2 then (data.1.2 : ZMod p) else 0

noncomputable def contributionComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding termEncoding finEncodingNatBool)
      (singletonEncoding (ZMod p)) (contribution p) := by
  let ein := ProductMachine.encoding termEncoding finEncodingNatBool
  have ht := productFirstTotalComputableInPolyTime termEncoding finEncodingNatBool
  have hc := productSecondTotalComputableInPolyTime termEncoding finEncodingNatBool
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hv := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hc) natEqualityComputableInPolyTime
  have ha := MachineComposition.comp hv (NatPrimeResidueMachine.computableInPolyTime p)
  have hz := constantEncodedComputableInPolyTime ein (singletonEncoding (ZMod p)) 0
  simpa only [Function.comp_def,contribution,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime ein (singletonEncoding (ZMod p)) ProductMachine.Symbol.separator heq ha hz

def coefficient (data : List SparseTerm × ℕ) : ZMod p :=
  (data.1.map (fun t => contribution p (t,data.2))).sum

noncomputable def coefficientComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding termEncoding) finEncodingNatBool)
      (singletonEncoding (ZMod p)) (coefficient p) :=
  MachineComposition.comp
    (encodedListMapWithContextComputableInPolyTime termEncoding (singletonEncoding (ZMod p)) finEncodingNatBool
      (contribution p) (contributionComputableInPolyTime p))
    FiniteFieldRowMachine.sumComputableInPolyTime

def coefficientFromColumn (data : ℕ × List SparseTerm) : ZMod p := coefficient p (data.2,data.1)

noncomputable def coefficientFromColumnComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (FoldMachine.listEncoding termEncoding))
      (singletonEncoding (ZMod p)) (coefficientFromColumn p) :=
  MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool (FoldMachine.listEncoding termEncoding))
    (coefficientComputableInPolyTime p)

def row (data : Equation × List ℕ) : FiniteFieldRowMachine.RowData (ZMod p) :=
  ((data.1.2.1 : ZMod p),data.2.map (fun col => coefficient p (data.1.2.2,col)))

noncomputable def rowComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding equationEncoding UnboundedParserMachine.natListEncoding)
      (FiniteFieldRowMachine.rowEncoding (F := ZMod p)) (row p) := by
  let et := FoldMachine.listEncoding termEncoding
  have he := productFirstTotalComputableInPolyTime equationEncoding UnboundedParserMachine.natListEncoding
  have hc := productSecondTotalComputableInPolyTime equationEncoding UnboundedParserMachine.natListEncoding
  have hb := MachineComposition.comp he (productSecondTotalComputableInPolyTime finEncodingNatBool
    (ProductMachine.encoding finEncodingNatBool et))
  have hrhs := MachineComposition.comp (MachineComposition.comp hb (productFirstTotalComputableInPolyTime finEncodingNatBool et))
    (NatPrimeResidueMachine.computableInPolyTime p)
  have hterms := MachineComposition.comp hb (productSecondTotalComputableInPolyTime finEncodingNatBool et)
  have hcoeff := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hterms)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (singletonEncoding (ZMod p)) et
      (coefficientFromColumn p) (coefficientFromColumnComputableInPolyTime p))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hrhs hcoeff

def hasPrime (e : Equation) : Bool := decide (e.1=p)

noncomputable def hasPrimeComputableInPolyTime :
    TM2ComputableInPolyTime equationEncoding finEncodingBoolBool (hasPrime p) := by
  have hn := productFirstTotalComputableInPolyTime finEncodingNatBool
    (ProductMachine.encoding finEncodingNatBool (FoldMachine.listEncoding termEncoding))
  have hp := constantEncodedComputableInPolyTime equationEncoding finEncodingNatBool p
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hp) natEqualityComputableInPolyTime

def equations (data : Output) : List Equation := data.2.filter (hasPrime p)

noncomputable def equationsComputableInPolyTime :
    TM2ComputableInPolyTime outputEncoding (FoldMachine.listEncoding equationEncoding) (equations p) := by
  have he := productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FoldMachine.listEncoding equationEncoding)
  have hu := constantEncodedComputableInPolyTime outputEncoding (singletonEncoding Unit) ()
  have hpred := MachineComposition.comp (productFirstTotalComputableInPolyTime equationEncoding (singletonEncoding Unit))
    (hasPrimeComputableInPolyTime p)
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hu)
    (ContextFilterMachine.computableInPolyTime equationEncoding (singletonEncoding Unit)
      (fun pair : Equation × Unit => hasPrime p pair.1) hpred)
  exact hf

def matrix (data : Output) : List (FiniteFieldRowMachine.RowData (ZMod p)) :=
  (equations p data).map (fun e => row p (e,data.1))

noncomputable def matrixComputableInPolyTime :
    TM2ComputableInPolyTime outputEncoding (FiniteFieldRowMachine.rowsEncoding (F := ZMod p)) (matrix p) := by
  have hc := productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FoldMachine.listEncoding equationEncoding)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator (equationsComputableInPolyTime p) hc)
    (encodedListMapWithContextComputableInPolyTime equationEncoding (FiniteFieldRowMachine.rowEncoding (F := ZMod p))
      UnboundedParserMachine.natListEncoding (row p) (rowComputableInPolyTime p))

def solve (data : Output) : Bool :=
  FiniteFieldRowMachine.solve (data.1.map (fun _ => ()),matrix p data)

noncomputable def solveComputableInPolyTime :
    TM2ComputableInPolyTime outputEncoding finEncodingBoolBool (solve p) := by
  have hc := productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FoldMachine.listEncoding equationEncoding)
  have hmarkers := MachineComposition.comp hc (encodedListMapComputableInPolyTime finEncodingNatBool (singletonEncoding Unit)
    (fun _ : ℕ => ()) (constantEncodedComputableInPolyTime finEncodingNatBool (singletonEncoding Unit) ()))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmarkers (matrixComputableInPolyTime p))
    FiniteFieldRowMachine.solveComputableInPolyTime

end ImpDichotomy.Complexity.PrimeSparseMatrixMachine
