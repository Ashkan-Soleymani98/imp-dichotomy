import ImpDichotomy.Complexity.FiniteFieldBasisCorrectness
import ImpDichotomy.Complexity.PrimeSparseMatrixCorrectness

/-!
# Actual natural-residue output of a prime-field affine solution basis

The external output alphabet is independent of the prime: every field
coordinate is written as its reduced binary natural residue. The decoder
casts those residues back into the fixed field and exactly recovers the
checked particular solution and independent kernel directions.
-/

namespace ImpDichotomy.Complexity.PrimeAffineOutputMachine

open Turing Computability MachineComposition IndexedPrimeEquationMachine

abbrev NaturalOutput := (Bool × List ℕ) × List (ℕ × List ℕ)
def naturalOutputEncoding : FinEncoding NaturalOutput :=
  ProductMachine.encoding (ProductMachine.encoding finEncodingBoolBool UnboundedParserMachine.natListEncoding)
    (FoldMachine.listEncoding (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding))
def taggedEncoding : FinEncoding (ℕ × NaturalOutput) := ProductMachine.encoding finEncodingNatBool naturalOutputEncoding

variable (p : ℕ) [Fact p.Prime]

def fieldOutputEncoding := ProductMachine.encoding (WitnessSearchMachine.outputEncoding (D := ZMod p))
  (FiniteFieldBasisMachine.basisEncoding (F := ZMod p))

def encodeOutput (data : (Bool × List (ZMod p)) × List (ℕ × List (ZMod p))) : NaturalOutput :=
  ((data.1.1,data.1.2.map ZMod.val),data.2.map (fun v => (v.1,v.2.map ZMod.val)))

def decodeOutput (data : NaturalOutput) : (Bool × List (ZMod p)) × List (ℕ × List (ZMod p)) :=
  ((data.1.1,data.1.2.map Nat.cast),data.2.map (fun v => (v.1,v.2.map Nat.cast)))

@[simp]
theorem decode_encodeOutput (data : (Bool × List (ZMod p)) × List (ℕ × List (ZMod p))) :
    decodeOutput p (encodeOutput p data)=data := by
  rcases data with ⟨⟨flag,values⟩,basis⟩
  simp only [encodeOutput,decodeOutput,List.map_map,Function.comp_def,ZMod.natCast_zmod_val,
    show (fun x : ZMod p => x)=id from rfl,List.map_id]
  change ((flag,values),basis.map (fun v => (v.1,v.2)))=((flag,values),basis)
  rw [show (fun v : ℕ × List (ZMod p) => (v.1,v.2))=id from rfl,List.map_id]

noncomputable def encodeOutputComputableInPolyTime :
    TM2ComputableInPolyTime (fieldOutputEncoding p) naturalOutputEncoding (encodeOutput p) := by
  let ef:=FiniteFieldRowMachine.coefficientsEncoding (F := ZMod p)
  let ep:=WitnessSearchMachine.outputEncoding (D := ZMod p)
  let eb:=FiniteFieldBasisMachine.basisEncoding (F := ZMod p)
  have hval:=finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun a : ZMod p => a.val)
  have hlist:=encodedListMapComputableInPolyTime (singletonEncoding (ZMod p)) finEncodingNatBool ZMod.val hval
  have hdir:=fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime finEncodingNatBool ef)
    (MachineComposition.comp (productSecondTotalComputableInPolyTime finEncodingNatBool ef) hlist)
  have hdirs:=encodedListMapComputableInPolyTime (FiniteFieldBasisMachine.directionEncoding (F := ZMod p))
    (ProductMachine.encoding finEncodingNatBool UnboundedParserMachine.natListEncoding)
    (fun v : ℕ × List (ZMod p) => (v.1,v.2.map ZMod.val)) hdir
  have hpoint:=fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime finEncodingBoolBool ef)
    (MachineComposition.comp (productSecondTotalComputableInPolyTime finEncodingBoolBool ef) hlist)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (MachineComposition.comp (productFirstTotalComputableInPolyTime ep eb) hpoint)
    (MachineComposition.comp (productSecondTotalComputableInPolyTime ep eb) hdirs)

noncomputable def fieldOutput (data : Output) : (Bool × List (ZMod p)) × List (ℕ × List (ZMod p)) :=
  FiniteFieldBasisMachine.output (data.1.map (fun _ => ()),PrimeSparseMatrixMachine.matrix p data)

noncomputable def fieldOutputComputableInPolyTime :
    TM2ComputableInPolyTime outputEncoding (fieldOutputEncoding p) (fieldOutput p) := by
  have hc:=productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FoldMachine.listEncoding equationEncoding)
  have hm:=MachineComposition.comp hc (encodedListMapComputableInPolyTime finEncodingNatBool (singletonEncoding Unit)
    (fun _ : ℕ => ()) (constantEncodedComputableInPolyTime finEncodingNatBool (singletonEncoding Unit) ()))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm
    (PrimeSparseMatrixMachine.matrixComputableInPolyTime p)) FiniteFieldBasisMachine.computableInPolyTime

noncomputable def output (data : Output) : ℕ × NaturalOutput := (p,encodeOutput p (fieldOutput p data))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime outputEncoding taggedEncoding (output p) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime outputEncoding finEncodingNatBool p)
    (MachineComposition.comp (fieldOutputComputableInPolyTime p) (encodeOutputComputableInPolyTime p))

theorem fieldOutput_canonical (data : Output) : fieldOutput p data=
    FiniteFieldBasisMachine.output (List.replicate data.1.length (),
      ((PrimeSparseMatrixMachine.equations p data).map (PrimeSparseMatrixMachine.vectorEquation p data.1)).map
        FiniteFieldRowMachine.canonical) := by
  rw [fieldOutput,PrimeSparseMatrixMachine.matrix_canonical]
  simp only [List.map_const']

theorem decode_output (data : Output) : decodeOutput p (output p data).2=
    FiniteFieldBasisMachine.output (List.replicate data.1.length (),
      ((PrimeSparseMatrixMachine.equations p data).map (PrimeSparseMatrixMachine.vectorEquation p data.1)).map
        FiniteFieldRowMachine.canonical) := by
  rw [output,decode_encodeOutput,fieldOutput_canonical]

end ImpDichotomy.Complexity.PrimeAffineOutputMachine
