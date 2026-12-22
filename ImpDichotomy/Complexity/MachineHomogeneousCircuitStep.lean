import ImpDichotomy.Complexity.MachineRationalRows
import ImpDichotomy.Complexity.MachineListOperations
import ImpDichotomy.Complexity.MachineOptionValue
import ImpDichotomy.Complexity.MachineConditional

/-! # Actual binary steps for a shared homogeneous arithmetic circuit

Gate references are ordinary binary indices into an explicit stack-held list
of coefficient vectors. Addition and scaling normalize their rational
outputs. Missing references use the empty vector. These conventions make
every step total, including malformed references and ragged arrays; the
later circuit-validity invariant identifies the intended acyclic semantics.
No machine step executes an unbounded rational or list operation directly.
-/

namespace ImpDichotomy.Complexity.HomogeneousCircuitMachine

open Turing Computability MachineComposition

abbrev Row := List RationalCoefficient
abbrev Gate := Bool × (RationalCoefficient × (ℕ × ℕ))

def rowEncoding : FinEncoding Row := RationalRowMachine.encoding

def rowsEncoding : FinEncoding (List Row) := FoldMachine.listEncoding rowEncoding

def indicesEncoding : FinEncoding (ℕ × ℕ) := ProductMachine.encoding finEncodingNatBool finEncodingNatBool

def payloadEncoding : FinEncoding (RationalCoefficient × (ℕ × ℕ)) :=
  ProductMachine.encoding RawFractionMachine.encoding indicesEncoding

def gateEncoding : FinEncoding Gate := ProductMachine.encoding finEncodingBoolBool payloadEncoding

def stepEncoding : FinEncoding (Gate × List Row) := ProductMachine.encoding gateEncoding rowsEncoding

def addEntry (pair : RationalCoefficient × (ℕ × Row)) : RationalCoefficient :=
  NormalizedFractionMachine.add (pair.1,IndexedPolynomialMachine.lookupValue (pair.2.1,pair.2.2))

noncomputable def addEntryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RawFractionMachine.encoding
      (ProductMachine.encoding finEncodingNatBool rowEncoding)) RawFractionMachine.encoding addEntry := by
  let ec := ProductMachine.encoding finEncodingNatBool rowEncoding
  have ha := productFirstTotalComputableInPolyTime RawFractionMachine.encoding ec
  have hb := MachineComposition.comp (productSecondTotalComputableInPolyTime RawFractionMachine.encoding ec)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  simpa only [Function.comp_def,addEntry,ec] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb) NormalizedFractionMachine.addComputableInPolyTime

def addRows (pair : Row × Row) : Row := IndexedContextMapMachine.mapFrom addEntry pair.2 0 pair.1

noncomputable def addRowsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding rowEncoding rowEncoding) rowEncoding addRows :=
  IndexedContextMapMachine.computableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding rowEncoding
    addEntry addEntryComputableInPolyTime

@[simp] theorem addRows_length (a b : Row) : (addRows (a,b)).length=a.length := by
  have hlen (xs : Row) (start : ℕ) : (IndexedContextMapMachine.mapFrom addEntry b start xs).length=xs.length := by
    induction xs generalizing start with
    | nil => rfl
    | cons x xs ih => simpa only [IndexedContextMapMachine.mapFrom,List.length_cons] using congrArg Nat.succ (ih (start+1))
  exact hlen a 0

theorem addRows_canonical {n : ℕ} (a b : Fin n → ℚ) :
    addRows (RationalRowMachine.canonicalRow a,RationalRowMachine.canonicalRow b)=
      RationalRowMachine.canonicalRow (fun i => a i+b i) := by
  unfold addRows RationalRowMachine.canonicalRow
  rw [RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [addEntry,Nat.zero_add]
  rw [show IndexedPolynomialMachine.lookupValue (i.val,List.ofFn (fun j => RationalCoefficient.ofRat (b j)))=
    RationalCoefficient.ofRat (b i) from RationalRowMachine.lookup_canonicalRow b i]
  simp only [NormalizedFractionMachine.add,NormalizedFractionMachine.normalize,
    RationalCoefficient.value_rawAdd,RationalCoefficient.value_ofRat]

theorem scaleRows_canonical {n : ℕ} (a : Fin n → ℚ) (c : RationalCoefficient) :
    RationalRowMachine.scale (RationalRowMachine.canonicalRow a,c)=
      RationalRowMachine.canonicalRow (fun i => c.value*a i) := by
  simp only [RationalRowMachine.scale,RationalRowMachine.canonicalRow,List.map_ofFn,
    Function.comp_def,NormalizedFractionMachine.mul,NormalizedFractionMachine.normalize,
    RationalCoefficient.value_rawMul,RationalCoefficient.value_ofRat,mul_comm]

def lookupRow (pair : List Row × ℕ) : Row := pair.1[pair.2]?.getD []

noncomputable def lookupRowComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding rowsEncoding finEncodingNatBool) rowEncoding lookupRow := by
  simpa only [Function.comp_def,lookupRow] using MachineComposition.comp
    (ListIndexMachine.computableInPolyTime rowEncoding) (optionGetDComputableInPolyTime rowEncoding [])

def firstRow (pair : Gate × List Row) : Row := lookupRow (pair.2,pair.1.2.2.1)

def secondRow (pair : Gate × List Row) : Row := lookupRow (pair.2,pair.1.2.2.2)

noncomputable def firstRowComputableInPolyTime :
    TM2ComputableInPolyTime stepEncoding rowEncoding firstRow := by
  have hg := productFirstTotalComputableInPolyTime gateEncoding rowsEncoding
  have hrs := productSecondTotalComputableInPolyTime gateEncoding rowsEncoding
  have hp := MachineComposition.comp hg (productSecondTotalComputableInPolyTime finEncodingBoolBool payloadEncoding)
  have hi := MachineComposition.comp hp (productSecondTotalComputableInPolyTime RawFractionMachine.encoding indicesEncoding)
  have ha := MachineComposition.comp hi (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  simpa only [Function.comp_def,firstRow] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrs ha) lookupRowComputableInPolyTime

noncomputable def secondRowComputableInPolyTime :
    TM2ComputableInPolyTime stepEncoding rowEncoding secondRow := by
  have hg := productFirstTotalComputableInPolyTime gateEncoding rowsEncoding
  have hrs := productSecondTotalComputableInPolyTime gateEncoding rowsEncoding
  have hp := MachineComposition.comp hg (productSecondTotalComputableInPolyTime finEncodingBoolBool payloadEncoding)
  have hi := MachineComposition.comp hp (productSecondTotalComputableInPolyTime RawFractionMachine.encoding indicesEncoding)
  have hb := MachineComposition.comp hi (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  simpa only [Function.comp_def,secondRow] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrs hb) lookupRowComputableInPolyTime

def evaluateGate (pair : Gate × List Row) : Row :=
  if pair.1.1 then RationalRowMachine.scale (firstRow pair,pair.1.2.1)
    else addRows (firstRow pair,secondRow pair)

noncomputable def evaluateGateComputableInPolyTime :
    TM2ComputableInPolyTime stepEncoding rowEncoding evaluateGate := by
  have hg := productFirstTotalComputableInPolyTime gateEncoding rowsEncoding
  have htag := MachineComposition.comp hg (productFirstTotalComputableInPolyTime finEncodingBoolBool payloadEncoding)
  have hp := MachineComposition.comp hg (productSecondTotalComputableInPolyTime finEncodingBoolBool payloadEncoding)
  have hc := MachineComposition.comp hp (productFirstTotalComputableInPolyTime RawFractionMachine.encoding indicesEncoding)
  have hs := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator firstRowComputableInPolyTime hc)
    RationalRowMachine.scaleComputableInPolyTime
  have ha := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator firstRowComputableInPolyTime secondRowComputableInPolyTime)
    addRowsComputableInPolyTime
  simpa only [Function.comp_def,evaluateGate] using ConditionalMachine.branchComputableInPolyTime stepEncoding rowEncoding
    ProductMachine.Symbol.separator htag hs ha

def step (pair : Gate × List Row) : List Row := pair.2++[evaluateGate pair]

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime stepEncoding rowsEncoding step := by
  have hrows := productSecondTotalComputableInPolyTime gateEncoding rowsEncoding
  have hnew := MachineComposition.comp evaluateGateComputableInPolyTime (FoldMachine.singletonComputableInPolyTime rowEncoding)
  simpa only [Function.comp_def,step] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows hnew) (FoldMachine.appendComputableInPolyTime rowEncoding)

@[simp] theorem step_length (g : Gate) (rows : List Row) : (step (g,rows)).length=rows.length+1 := by
  simp only [step,List.length_append,List.length_singleton]

def run (gates : List Gate) (initial : List Row) : List Row := FoldMachine.fold step gates initial

@[simp] theorem run_length (gates : List Gate) (initial : List Row) : (run gates initial).length=initial.length+gates.length := by
  induction gates generalizing initial with
  | nil => simp [run,FoldMachine.fold_nil]
  | cons g gates ih =>
    rw [run,FoldMachine.fold_cons]
    change (run gates (step (g,initial))).length=_
    rw [ih,step_length,List.length_cons]
    omega

end ImpDichotomy.Complexity.HomogeneousCircuitMachine
