import ImpDichotomy.Complexity.MachineFiniteFieldDot
import ImpDichotomy.Complexity.MachineFiniteFieldBasis

/-! # Actual evaluation of a stack-held finite-field affine parameterization

The supplied point drives the output scan. Every column of the direction
list is read by binary-index lookup, and the field dot product forms its
parameter combination. Ragged and mismatched words are zero padded.
-/

namespace ImpDichotomy.Complexity.FiniteFieldAffineMapMachine

open Turing Computability MachineComposition FiniteFieldRowMachine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Direction := ℕ × List F
abbrev AffineData := List F × List (Direction (F := F))
abbrev vectorEncoding := coefficientsEncoding (F := F)
abbrev directionEncoding := FiniteFieldBasisMachine.directionEncoding (F := F)
abbrev basisEncoding := FiniteFieldBasisMachine.basisEncoding (F := F)
def affineEncoding := ProductMachine.encoding (vectorEncoding (F := F)) (basisEncoding (F := F))
def inputEncoding := ProductMachine.encoding (vectorEncoding (F := F)) (affineEncoding (F := F))

def columnEntry (input : Direction (F := F) × ℕ) : F := input.1.2[input.2]?.getD 0

noncomputable def columnEntryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (directionEncoding (F := F)) finEncodingNatBool)
      (scalarEncoding (F := F)) columnEntry := by
  have hr:=productFirstTotalComputableInPolyTime (directionEncoding (F := F)) finEncodingNatBool
  have hi:=productSecondTotalComputableInPolyTime (directionEncoding (F := F)) finEncodingNatBool
  have hv:=MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingNatBool (vectorEncoding (F := F)))
  exact MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hi)
    (ListIndexMachine.computableInPolyTime (scalarEncoding (F := F))))
    (optionGetDComputableInPolyTime (scalarEncoding (F := F)) (0 : F))

def column (input : List (Direction (F := F)) × ℕ) : List F := input.1.map (fun row => columnEntry (row,input.2))

noncomputable def columnComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (basisEncoding (F := F)) finEncodingNatBool) (vectorEncoding (F := F)) column :=
  encodedListMapWithContextComputableInPolyTime (directionEncoding (F := F)) (scalarEncoding (F := F)) finEncodingNatBool
    columnEntry columnEntryComputableInPolyTime

def contextEncoding := ProductMachine.encoding (vectorEncoding (F := F)) (basisEncoding (F := F))
def entryEncoding := ProductMachine.encoding (scalarEncoding (F := F))
  (ProductMachine.encoding finEncodingNatBool (contextEncoding (F := F)))

def entry (input : F × (ℕ × (List F × List (Direction (F := F))))) : F :=
  input.1+FiniteFieldDotMachine.dot (input.2.2.1,column (input.2.2.2,input.2.1))

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (F := F)) (scalarEncoding (F := F)) entry := by
  have hp:=productFirstTotalComputableInPolyTime (scalarEncoding (F := F)) (ProductMachine.encoding finEncodingNatBool (contextEncoding (F := F)))
  have hx:=productSecondTotalComputableInPolyTime (scalarEncoding (F := F)) (ProductMachine.encoding finEncodingNatBool (contextEncoding (F := F)))
  have hi:=MachineComposition.comp hx (productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (F := F)))
  have hc:=MachineComposition.comp hx (productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (F := F)))
  have hz:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) (basisEncoding (F := F)))
  have hb:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime (vectorEncoding (F := F)) (basisEncoding (F := F)))
  have hcol:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hi) columnComputableInPolyTime
  have hdot:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hcol) FiniteFieldDotMachine.computableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hdot)
    (FiniteEncodedFunctionMachine.computableInPolyTime
      (ProductMachine.encoding (scalarEncoding (F := F)) (scalarEncoding (F := F))) (scalarEncoding (F := F))
      (0 : F) 0 (fun pair : F × F => pair.1+pair.2))

def apply (input : List F × AffineData (F := F)) : List F :=
  IndexedContextMapMachine.mapFrom entry (input.1,input.2.2) 0 input.2.1

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (vectorEncoding (F := F)) apply := by
  have hz:=productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) (affineEncoding (F := F))
  have ha:=productSecondTotalComputableInPolyTime (vectorEncoding (F := F)) (affineEncoding (F := F))
  have hp:=MachineComposition.comp ha (productFirstTotalComputableInPolyTime (vectorEncoding (F := F)) (basisEncoding (F := F)))
  have hb:=MachineComposition.comp ha (productSecondTotalComputableInPolyTime (vectorEncoding (F := F)) (basisEncoding (F := F)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hz hb))
    (IndexedContextMapMachine.computableInPolyTime (scalarEncoding (F := F)) (scalarEncoding (F := F))
      (contextEncoding (F := F)) entry entryComputableInPolyTime)

variable {n k : ℕ}

theorem column_ofFn (basis : Fin k → Fin n → F) (labels : Fin k → ℕ) (j : Fin n) :
    column (List.ofFn (fun i => (labels i,List.ofFn (basis i))),j.val)=List.ofFn (fun i => basis i j) := by
  rw [column,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_def,columnEntry,List.getElem?_ofFn,Fin.is_lt,dif_pos,Option.getD_some]

theorem apply_ofFn (point : Fin n → F) (basis : Fin k → Fin n → F) (labels : Fin k → ℕ) (z : Fin k → F) :
    apply (List.ofFn z,(List.ofFn point,List.ofFn (fun i => (labels i,List.ofFn (basis i)))))=
      List.ofFn (AffineEquationTransport.parameterize point basis z) := by
  rw [apply,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [entry,Nat.zero_add,column_ofFn,FiniteFieldDotMachine.dot_ofFn,AffineEquationTransport.dot,
    AffineEquationTransport.parameterize,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end ImpDichotomy.Complexity.FiniteFieldAffineMapMachine
