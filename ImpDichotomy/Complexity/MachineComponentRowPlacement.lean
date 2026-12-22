import ImpDichotomy.Complexity.MachineIndicatorColumnCodes
import ImpDichotomy.Complexity.MachineComponentRecipes

/-! # Actual placement of local component rows in global columns

A global column carries its sorted scope and binary local-assignment code.
Each local recipe contributes at most once from each side, using actual
scope-list equality and binary-index lookup. Both contributions are added,
which is necessary when the two scopes coincide. All lookups and arithmetic
are total, and all data remain on stacks.
-/

namespace ImpDichotomy.Complexity.ComponentPlacementMachine

open Turing Computability MachineComposition

abbrev Column := IndicatorColumnMachine.Column
abbrev Recipe := ComponentRecipeMachine.Recipe
abbrev Context := (List ℕ × List ℕ) × Recipe
abbrev scopeEncoding := FiniteSupportMachine.encoding
abbrev columnEncoding := IndicatorColumnMachine.columnEncoding

def scopePairEncoding : FinEncoding (List ℕ × List ℕ) := ProductMachine.encoding scopeEncoding scopeEncoding

def sideEncoding : FinEncoding (List ℕ × List RationalCoefficient) := ProductMachine.encoding scopeEncoding RationalRowMachine.encoding

def contextEncoding : FinEncoding Context := ProductMachine.encoding scopePairEncoding ComponentRecipeMachine.recipeEncoding

def side (pair : Column × (List ℕ × List RationalCoefficient)) : RationalCoefficient :=
  if pair.1.1=pair.2.1 then IndexedPolynomialMachine.lookupValue (pair.1.2,pair.2.2) else .rawZero

noncomputable def sideComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding columnEncoding sideEncoding) RawFractionMachine.encoding side := by
  let ein := ProductMachine.encoding columnEncoding sideEncoding
  have hc := productFirstTotalComputableInPolyTime columnEncoding sideEncoding
  have hs := productSecondTotalComputableInPolyTime columnEncoding sideEncoding
  have hscope := MachineComposition.comp hc (productFirstTotalComputableInPolyTime scopeEncoding finEncodingNatBool)
  have hi := MachineComposition.comp hc (productSecondTotalComputableInPolyTime scopeEncoding finEncodingNatBool)
  have htarget := MachineComposition.comp hs (productFirstTotalComputableInPolyTime scopeEncoding RationalRowMachine.encoding)
  have hvalues := MachineComposition.comp hs (productSecondTotalComputableInPolyTime scopeEncoding RationalRowMachine.encoding)
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hscope htarget)
    NatListEqualityMachine.computableInPolyTime
  have hget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hvalues)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  have hz := constantEncodedComputableInPolyTime ein RawFractionMachine.encoding RationalCoefficient.rawZero
  simpa only [Function.comp_def,side,ein,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime ein RawFractionMachine.encoding .separator htest hget hz

def entry (pair : Column × Context) : RationalCoefficient :=
  NormalizedFractionMachine.add
    (side (pair.1,(pair.2.1.1,pair.2.2.1)),side (pair.1,(pair.2.1.2,pair.2.2.2)))

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding columnEncoding contextEncoding) RawFractionMachine.encoding entry := by
  have hcol := productFirstTotalComputableInPolyTime columnEncoding contextEncoding
  have hctx := productSecondTotalComputableInPolyTime columnEncoding contextEncoding
  have hscopes := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime scopePairEncoding ComponentRecipeMachine.recipeEncoding)
  have hrecipe := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime scopePairEncoding ComponentRecipeMachine.recipeEncoding)
  have hlScope := MachineComposition.comp hscopes (productFirstTotalComputableInPolyTime scopeEncoding scopeEncoding)
  have hrScope := MachineComposition.comp hscopes (productSecondTotalComputableInPolyTime scopeEncoding scopeEncoding)
  have hlValues := MachineComposition.comp hrecipe (productFirstTotalComputableInPolyTime RationalRowMachine.encoding RationalRowMachine.encoding)
  have hrValues := MachineComposition.comp hrecipe (productSecondTotalComputableInPolyTime RationalRowMachine.encoding RationalRowMachine.encoding)
  have hlData := fanoutComputableInPolyTime ProductMachine.Symbol.separator hlScope hlValues
  have hrData := fanoutComputableInPolyTime ProductMachine.Symbol.separator hrScope hrValues
  have hl := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcol hlData) sideComputableInPolyTime
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcol hrData) sideComputableInPolyTime
  simpa only [Function.comp_def,entry] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr) NormalizedFractionMachine.addComputableInPolyTime

def row (pair : List Column × Context) : List RationalCoefficient := pair.1.map (fun c => entry (c,pair.2))

noncomputable def rowComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding IndicatorColumnMachine.outputEncoding contextEncoding)
      RationalRowMachine.encoding row :=
  encodedListMapWithContextComputableInPolyTime columnEncoding RawFractionMachine.encoding contextEncoding
    entry entryComputableInPolyTime

def place (pair : Recipe × ((List ℕ × List ℕ) × List Column)) : List RationalCoefficient :=
  row (pair.2.2,(pair.2.1,pair.1))

noncomputable def placeComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding ComponentRecipeMachine.recipeEncoding
      (ProductMachine.encoding scopePairEncoding IndicatorColumnMachine.outputEncoding)) RationalRowMachine.encoding place := by
  let ec := ProductMachine.encoding scopePairEncoding IndicatorColumnMachine.outputEncoding
  have hr := productFirstTotalComputableInPolyTime ComponentRecipeMachine.recipeEncoding ec
  have hc := productSecondTotalComputableInPolyTime ComponentRecipeMachine.recipeEncoding ec
  have hscope := MachineComposition.comp hc (productFirstTotalComputableInPolyTime scopePairEncoding IndicatorColumnMachine.outputEncoding)
  have hcolumns := MachineComposition.comp hc (productSecondTotalComputableInPolyTime scopePairEncoding IndicatorColumnMachine.outputEncoding)
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hscope hr
  simpa only [Function.comp_def,place,ec] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcolumns hctx) rowComputableInPolyTime

def rows (pair : List Recipe × ((List ℕ × List ℕ) × List Column)) : List (List RationalCoefficient) :=
  pair.1.map (fun recipe => place (recipe,pair.2))

noncomputable def rowsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding ComponentRecipeMachine.outputEncoding
      (ProductMachine.encoding scopePairEncoding IndicatorColumnMachine.outputEncoding)) RowReductionMachine.encoding rows :=
  encodedListMapWithContextComputableInPolyTime ComponentRecipeMachine.recipeEncoding RationalRowMachine.encoding
    (ProductMachine.encoding scopePairEncoding IndicatorColumnMachine.outputEncoding) place placeComputableInPolyTime

@[simp] theorem row_length (pair : List Column × Context) : (row pair).length=pair.1.length := List.length_map _

@[simp] theorem rows_length (pair : List Recipe × ((List ℕ × List ℕ) × List Column)) :
    (rows pair).length=pair.1.length := List.length_map _

end ImpDichotomy.Complexity.ComponentPlacementMachine
