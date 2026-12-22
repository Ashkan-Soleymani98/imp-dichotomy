import ImpDichotomy.Complexity.MachineHomogeneousCircuit
import ImpDichotomy.Complexity.MachineMonomialOrder
import ImpDichotomy.Complexity.MachineMonomialCodes

/-! # Actual coefficient-vector initialization for displayed monomials

One scan of the explicit bounded-monomial catalogue emits a zero or one
coefficient according to equality of exponent multiplicities. The existing
scale input uses the empty factor word. Repeated leaves remain separate
inputs, so circuit sharing and duplicate displayed monomials are retained.
-/

namespace ImpDichotomy.Complexity.HomogeneousCircuitInputMachine

open Turing Computability MachineComposition

abbrev Word := List ℕ
abbrev Catalogue := List Word

def wordEncoding : FinEncoding Word := MonomialCodeMachine.wordEncoding

def catalogueEncoding : FinEncoding Catalogue := MonomialCodeMachine.outputEncoding

def coefficient (pair : Word × Word) : RationalCoefficient :=
  if MonomialOrderMachine.equalExponents pair then RationalCoefficient.rawOne else RationalCoefficient.rawZero

noncomputable def coefficientComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding wordEncoding wordEncoding) RawFractionMachine.encoding coefficient :=
  ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator
    MonomialOrderMachine.equalExponentsComputableInPolyTime
    (constantEncodedComputableInPolyTime _ RawFractionMachine.encoding RationalCoefficient.rawOne)
    (constantEncodedComputableInPolyTime _ RawFractionMachine.encoding RationalCoefficient.rawZero)

def vector (pair : Word × Catalogue) : HomogeneousCircuitMachine.Row :=
  pair.2.map (fun word => coefficient (word,pair.1))

noncomputable def vectorComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding wordEncoding catalogueEncoding)
      HomogeneousCircuitMachine.rowEncoding vector := by
  have hs:=productSwapComputableInPolyTime wordEncoding catalogueEncoding
  have hm:=encodedListMapWithContextComputableInPolyTime wordEncoding RawFractionMachine.encoding wordEncoding
    coefficient coefficientComputableInPolyTime
  simpa only [Function.comp_def,vector] using MachineComposition.comp hs hm

@[simp] theorem vector_length (word : Word) (catalogue : Catalogue) : (vector (word,catalogue)).length=catalogue.length :=
  by simp only [vector,List.length_map]

def initial (pair : Catalogue × Catalogue) : List HomogeneousCircuitMachine.Row :=
  vector ([],pair.2)::pair.1.map (fun word => vector (word,pair.2))

noncomputable def initialComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding catalogueEncoding catalogueEncoding)
      HomogeneousCircuitMachine.rowsEncoding initial := by
  let ei:=ProductMachine.encoding catalogueEncoding catalogueEncoding
  have hc:=productSecondTotalComputableInPolyTime catalogueEncoding catalogueEncoding
  have hz:=constantEncodedComputableInPolyTime ei wordEncoding []
  have hv:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hc) vectorComputableInPolyTime
  have hhead:=MachineComposition.comp hv (FoldMachine.singletonComputableInPolyTime HomogeneousCircuitMachine.rowEncoding)
  have htail:=encodedListMapWithContextComputableInPolyTime wordEncoding HomogeneousCircuitMachine.rowEncoding
    catalogueEncoding vector vectorComputableInPolyTime
  have h:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hhead htail)
    (FoldMachine.appendComputableInPolyTime HomogeneousCircuitMachine.rowEncoding)
  simpa only [Function.comp_def,initial,List.singleton_append] using h

@[simp] theorem initial_length (leaves catalogue : Catalogue) : (initial (leaves,catalogue)).length=leaves.length+1 := by
  simp only [initial,List.length_cons,List.length_map,Nat.add_comm]

theorem initial_width (leaves catalogue : Catalogue) :
    HomogeneousCircuitMachine.WidthBound (initial (leaves,catalogue)) catalogue.length := by
  intro row hr
  rcases List.mem_cons.mp hr with he | hm
  · subst row
    exact (vector_length [] catalogue).le
  · obtain ⟨word,hw,rfl⟩:=List.mem_map.mp hm
    exact (vector_length word catalogue).le

end ImpDichotomy.Complexity.HomogeneousCircuitInputMachine
