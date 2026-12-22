import ImpDichotomy.Complexity.MachineHomogeneousCircuitInputs
import ImpDichotomy.Complexity.MachineCoefficientPolynomial
import ImpDichotomy.Complexity.MachineUnboundedEncoder

/-! # An actual sparse-polynomial writer from an explicit shared circuit

The source retains its original declarations/constraints, a list of whole
monomial factor words, a shared arithmetic gate list and its final binary
reference. All coefficient vectors and the final sparse polynomial are
computed by genuine finite TM2 programs. The tag convention is0=ADD and
nonzero=SCALE; syntactic validation is separate from this total raw writer.
-/

namespace ImpDichotomy.Complexity.HomogeneousExpansionMachine

open Turing Computability MachineComposition

abbrev RawGate := ℕ × (RationalCoefficient × (ℕ × ℕ))
abbrev InstanceData := List Unit × List BinaryInput.Unbounded.ConstraintData
abbrev Data := InstanceData × (HomogeneousCircuitInputMachine.Catalogue × (List RawGate × ℕ))

def rawGateEncoding : FinEncoding RawGate :=
  ProductMachine.encoding finEncodingNatBool HomogeneousCircuitMachine.payloadEncoding

def rawGatesEncoding : FinEncoding (List RawGate) := FoldMachine.listEncoding rawGateEncoding

def instanceEncoding : FinEncoding InstanceData := ProductMachine.encoding
  UnboundedParserMachine.declarationEncoding UnboundedParserMachine.constraintListEncoding

def tailEncoding : FinEncoding (List RawGate × ℕ) := ProductMachine.encoding rawGatesEncoding finEncodingNatBool

def bodyEncoding : FinEncoding (HomogeneousCircuitInputMachine.Catalogue × (List RawGate × ℕ)) :=
  ProductMachine.encoding HomogeneousCircuitInputMachine.catalogueEncoding tailEncoding

def encoding : FinEncoding Data := ProductMachine.encoding instanceEncoding bodyEncoding

def prepareGate (g : RawGate) : HomogeneousCircuitMachine.Gate := (!decide (g.1=0),g.2)

noncomputable def prepareGateComputableInPolyTime :
    TM2ComputableInPolyTime rawGateEncoding HomogeneousCircuitMachine.gateEncoding prepareGate := by
  have ht:=productFirstTotalComputableInPolyTime finEncodingNatBool HomogeneousCircuitMachine.payloadEncoding
  have hz:=constantEncodedComputableInPolyTime rawGateEncoding finEncodingNatBool 0
  have he:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hz) natEqualityComputableInPolyTime
  have hb:=MachineComposition.comp he booleanNotComputableInPolyTime
  simpa only [Function.comp_def,prepareGate] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hb
    (productSecondTotalComputableInPolyTime finEncodingNatBool HomogeneousCircuitMachine.payloadEncoding)

noncomputable def gatesComputableInPolyTime :
    TM2ComputableInPolyTime rawGatesEncoding (FoldMachine.listEncoding HomogeneousCircuitMachine.gateEncoding)
      (List.map prepareGate) := encodedListMapComputableInPolyTime _ _ prepareGate prepareGateComputableInPolyTime

noncomputable def declarationsComputableInPolyTime :
    TM2ComputableInPolyTime encoding UnboundedParserMachine.declarationEncoding (fun q : Data => q.1.1) :=
  MachineComposition.comp (productFirstTotalComputableInPolyTime instanceEncoding bodyEncoding)
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding UnboundedParserMachine.constraintListEncoding)

noncomputable def columnsComputableInPolyTime :
    TM2ComputableInPolyTime encoding UnitVectorMachine.columnsEncoding (fun q : Data => q.1.1) := by
  have hu:=constantEncodedComputableInPolyTime PrefixParserMachine.unitEncoding (singletonEncoding Unit) ()
  have hm:=encodedListMapComputableInPolyTime PrefixParserMachine.unitEncoding (singletonEncoding Unit) (fun _ : Unit => ()) hu
  have hi : TM2ComputableInPolyTime UnboundedParserMachine.declarationEncoding UnitVectorMachine.columnsEncoding id := by
    have hidentity : (fun _ : Unit => ())=id := by funext u; cases u; rfl
    have hmapIdentity : List.map (id : Unit → Unit)=id := by funext xs; exact List.map_id xs
    simpa only [hidentity,hmapIdentity] using hm
  have h:=MachineComposition.comp declarationsComputableInPolyTime hi
  simpa only [Function.comp_def,id_eq] using h

noncomputable def constraintsComputableInPolyTime :
    TM2ComputableInPolyTime encoding UnboundedParserMachine.constraintListEncoding (fun q : Data => q.1.2) :=
  MachineComposition.comp (productFirstTotalComputableInPolyTime instanceEncoding bodyEncoding)
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.declarationEncoding UnboundedParserMachine.constraintListEncoding)

noncomputable def bodyComputableInPolyTime := productSecondTotalComputableInPolyTime instanceEncoding bodyEncoding
noncomputable def leavesComputableInPolyTime := MachineComposition.comp bodyComputableInPolyTime
  (productFirstTotalComputableInPolyTime HomogeneousCircuitInputMachine.catalogueEncoding tailEncoding)
noncomputable def tailComputableInPolyTime := MachineComposition.comp bodyComputableInPolyTime
  (productSecondTotalComputableInPolyTime HomogeneousCircuitInputMachine.catalogueEncoding tailEncoding)
noncomputable def rawGatesComputableInPolyTime := MachineComposition.comp tailComputableInPolyTime
  (productFirstTotalComputableInPolyTime rawGatesEncoding finEncodingNatBool)
noncomputable def referenceComputableInPolyTime := MachineComposition.comp tailComputableInPolyTime
  (productSecondTotalComputableInPolyTime rawGatesEncoding finEncodingNatBool)

def vector (d : ℕ) (q : Data) : HomogeneousCircuitMachine.Row :=
  HomogeneousCircuitMachine.output ((q.2.2.1.map prepareGate,
    HomogeneousCircuitInputMachine.initial (q.2.1,MonomialCodeMachine.codes d q.1.1)),q.2.2.2)

noncomputable def vectorComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding HomogeneousCircuitMachine.rowEncoding (vector d) := by
  have hc:=MachineComposition.comp columnsComputableInPolyTime (MonomialCodeMachine.computableInPolyTime d)
  have hi:=MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator leavesComputableInPolyTime hc)
    HomogeneousCircuitInputMachine.initialComputableInPolyTime
  have hg:=MachineComposition.comp rawGatesComputableInPolyTime gatesComputableInPolyTime
  have h:=MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hi) referenceComputableInPolyTime)
    HomogeneousCircuitMachine.outputComputableInPolyTime
  simpa only [Function.comp_def,vector] using h

def write (d : ℕ) (q : Data) : BinaryInput.Unbounded.InputData :=
  (q.1.1,(q.1.2,CoefficientPolynomialMachine.terms d (q.1.1,vector d q)))

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding UnboundedParserMachine.inputEncoding (write d) := by
  have ht:=MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator columnsComputableInPolyTime (vectorComputableInPolyTime d))
    (CoefficientPolynomialMachine.computableInPolyTime d)
  simpa only [Function.comp_def,write] using fanoutComputableInPolyTime ProductMachine.Symbol.separator declarationsComputableInPolyTime
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator constraintsComputableInPolyTime ht)

def binary (d : ℕ) (q : Data) : Bits := BinaryInput.Unbounded.inputCodec.encode (write d q)

noncomputable def binaryComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding bitsEncoding (binary d) := by
  simpa only [Function.comp_def,binary] using MachineComposition.comp (computableInPolyTime d) UnboundedEncoderMachine.computableInPolyTime

theorem binary_decode (d : ℕ) (q : Data) : BinaryInput.Unbounded.inputCodec.decode (binary d q)=some (write d q) :=
  BinaryInput.Unbounded.inputCodec.decode_encode _

@[simp] theorem write_declarations (d : ℕ) (q : Data) : (write d q).1=q.1.1 := rfl
@[simp] theorem write_constraints (d : ℕ) (q : Data) : (write d q).2.1=q.1.2 := rfl

end ImpDichotomy.Complexity.HomogeneousExpansionMachine
