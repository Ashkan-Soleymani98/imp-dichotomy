import ImpDichotomy.Complexity.MachineBlockScopes
import ImpDichotomy.Complexity.MachineListFlatten

/-!
# Actual binary writing of indexed prime-field equations

Local equation recipes carry a prime, a right side, and triples of source
position, local coordinate and coefficient. The program computes each
global column as `variable * dimension + coordinate`. All indices and
coefficients remain binary stack data. Explicit declared variables produce
all their padded columns, including unused variables.
-/

namespace ImpDichotomy.Complexity.IndexedPrimeEquationMachine

open Turing Computability MachineComposition

abbrev TermRecipe := (ℕ × ℕ) × ℕ
abbrev EquationRecipe := ℕ × (ℕ × List TermRecipe)
abbrev SparseTerm := ℕ × ℕ
abbrev Equation := ℕ × (ℕ × List SparseTerm)
abbrev Constraint := List ℕ × List EquationRecipe
abbrev Input := List ℕ × List Constraint
abbrev Output := List ℕ × List Equation

def termRecipeEncoding : FinEncoding TermRecipe :=
  ProductMachine.encoding BlockScopeMachine.entryEncoding finEncodingNatBool
def equationRecipeEncoding : FinEncoding EquationRecipe :=
  ProductMachine.encoding finEncodingNatBool
    (ProductMachine.encoding finEncodingNatBool (FoldMachine.listEncoding termRecipeEncoding))
def termEncoding : FinEncoding SparseTerm := BlockScopeMachine.entryEncoding
def equationEncoding : FinEncoding Equation :=
  ProductMachine.encoding finEncodingNatBool
    (ProductMachine.encoding finEncodingNatBool (FoldMachine.listEncoding termEncoding))
def constraintEncoding : FinEncoding Constraint :=
  ProductMachine.encoding UnboundedParserMachine.natListEncoding (FoldMachine.listEncoding equationRecipeEncoding)
def inputEncoding : FinEncoding Input :=
  ProductMachine.encoding UnboundedParserMachine.natListEncoding (FoldMachine.listEncoding constraintEncoding)
def outputEncoding : FinEncoding Output :=
  ProductMachine.encoding UnboundedParserMachine.natListEncoding (FoldMachine.listEncoding equationEncoding)

def term (dimension : ℕ) (data : TermRecipe × List ℕ) : SparseTerm :=
  (BlockScopeMachine.entry dimension (data.1.1,data.2),data.1.2)

noncomputable def termComputableInPolyTime (dimension : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding termRecipeEncoding UnboundedParserMachine.natListEncoding)
      termEncoding (term dimension) := by
  have ht := productFirstTotalComputableInPolyTime termRecipeEncoding UnboundedParserMachine.natListEncoding
  have hs := productSecondTotalComputableInPolyTime termRecipeEncoding UnboundedParserMachine.natListEncoding
  have hi := MachineComposition.comp ht
    (productFirstTotalComputableInPolyTime BlockScopeMachine.entryEncoding finEncodingNatBool)
  have hc := MachineComposition.comp ht
    (productSecondTotalComputableInPolyTime BlockScopeMachine.entryEncoding finEncodingNatBool)
  have hcol := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hs)
    (BlockScopeMachine.entryComputableInPolyTime dimension)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hcol hc

def equation (dimension : ℕ) (data : EquationRecipe × List ℕ) : Equation :=
  (data.1.1,(data.1.2.1,data.1.2.2.map (fun t => term dimension (t,data.2))))

noncomputable def equationComputableInPolyTime (dimension : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding equationRecipeEncoding UnboundedParserMachine.natListEncoding)
      equationEncoding (equation dimension) := by
  let er := FoldMachine.listEncoding termRecipeEncoding
  have he := productFirstTotalComputableInPolyTime equationRecipeEncoding UnboundedParserMachine.natListEncoding
  have hs := productSecondTotalComputableInPolyTime equationRecipeEncoding UnboundedParserMachine.natListEncoding
  have hp := MachineComposition.comp he
    (productFirstTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool er))
  have hb := MachineComposition.comp he
    (productSecondTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool er))
  have hr := MachineComposition.comp hb (productFirstTotalComputableInPolyTime finEncodingNatBool er)
  have ht := MachineComposition.comp hb (productSecondTotalComputableInPolyTime finEncodingNatBool er)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hs)
    (encodedListMapWithContextComputableInPolyTime termRecipeEncoding termEncoding
      UnboundedParserMachine.natListEncoding (term dimension) (termComputableInPolyTime dimension))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hm)

def constraint (dimension : ℕ) (data : Constraint) : List Equation :=
  data.2.map (fun e => equation dimension (e,data.1))

noncomputable def constraintComputableInPolyTime (dimension : ℕ) :
    TM2ComputableInPolyTime constraintEncoding (FoldMachine.listEncoding equationEncoding) (constraint dimension) := by
  have hs := productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FoldMachine.listEncoding equationRecipeEncoding)
  have hr := productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FoldMachine.listEncoding equationRecipeEncoding)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hs)
    (encodedListMapWithContextComputableInPolyTime equationRecipeEncoding equationEncoding
      UnboundedParserMachine.natListEncoding (equation dimension) (equationComputableInPolyTime dimension))

def columns (dimension : ℕ) (x : ℕ) : List ℕ :=
  (List.range dimension).map (fun j => x * dimension + j)

noncomputable def columnsComputableInPolyTime (dimension : ℕ) :
    TM2ComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding (columns dimension) := by
  have hx := idComputableInPolyTime finEncodingNatBool
  have hd := constantEncodedComputableInPolyTime finEncodingNatBool finEncodingNatBool dimension
  have hmul := MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime
  have hoff := MachineComposition.comp (fanoutComputableInPolyTime false hx hd) hmul
  have hcols := constantEncodedComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding (List.range dimension)
  have h := MachineComposition.comp (fanoutComputableInPolyTime false hcols hoff) IndexShiftMachine.indicesComputableInPolyTime
  have heq : (fun x : ℕ => IndexShiftMachine.indices (List.range dimension,x*dimension)) = columns dimension := by
    rfl
  have h' : TM2ComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
      (fun x : ℕ => IndexShiftMachine.indices (List.range dimension,x*dimension)) := by
    simpa [Function.comp_def] using h
  rw [heq] at h'
  exact h'

def write (dimension : ℕ) (data : Input) : Output :=
  (data.1.flatMap (columns dimension),data.2.flatMap (constraint dimension))

noncomputable def computableInPolyTime (dimension : ℕ) :
    TM2ComputableInPolyTime inputEncoding outputEncoding (write dimension) := by
  have hv := productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FoldMachine.listEncoding constraintEncoding)
  have hc := productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding
    (FoldMachine.listEncoding constraintEncoding)
  have hcols := MachineComposition.comp hv (ListFlattenMachine.flatMapComputableInPolyTime
    finEncodingNatBool finEncodingNatBool (columns dimension) (columnsComputableInPolyTime dimension))
  have heqs := MachineComposition.comp hc (ListFlattenMachine.flatMapComputableInPolyTime
    constraintEncoding equationEncoding (constraint dimension) (constraintComputableInPolyTime dimension))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols heqs

theorem columns_length (dimension x : ℕ) : (columns dimension x).length = dimension := by
  simp [columns]

theorem write_columns_length (dimension : ℕ) (data : Input) :
    (write dimension data).1.length = data.1.length * dimension := by
  simp [write,columns]

theorem mem_columns {dimension x j : ℕ} (hj : j < dimension) :
    x * dimension + j ∈ columns dimension x := by
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩

end ImpDichotomy.Complexity.IndexedPrimeEquationMachine
