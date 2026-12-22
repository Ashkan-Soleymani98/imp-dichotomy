import ImpDichotomy.Complexity.MachineFiniteDataLookup
import ImpDichotomy.Complexity.MachineIndexShift

/-!
# Actual fixed-dimensional column-block scope construction

A recipe consists of source argument positions and fixed column numbers.
Each output index is computed as original-variable-index times the fixed
block dimension plus its column. Source indices are binary stack data.
-/

namespace ImpDichotomy.Complexity.BlockScopeMachine

open Turing Computability MachineComposition

abbrev Recipe := List (ℕ × ℕ)
def entryEncoding : FinEncoding (ℕ × ℕ) := ProductMachine.encoding finEncodingNatBool finEncodingNatBool
def recipeEncoding : FinEncoding Recipe := FoldMachine.listEncoding entryEncoding

def entry (dimension : ℕ) (pair : (ℕ × ℕ) × List ℕ) : ℕ :=
  pair.2[pair.1.1]?.getD 0 * dimension + pair.1.2

noncomputable def entryComputableInPolyTime (dimension : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding entryEncoding UnboundedParserMachine.natListEncoding)
      finEncodingNatBool (entry dimension) := by
  let ein := ProductMachine.encoding entryEncoding UnboundedParserMachine.natListEncoding
  have he := productFirstTotalComputableInPolyTime entryEncoding UnboundedParserMachine.natListEncoding
  have hs := productSecondTotalComputableInPolyTime entryEncoding UnboundedParserMachine.natListEncoding
  have hp := MachineComposition.comp he (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hc := MachineComposition.comp he (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hp)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  have hx := MachineComposition.comp hget (optionGetDComputableInPolyTime finEncodingNatBool 0)
  have hd := constantEncodedComputableInPolyTime ein finEncodingNatBool dimension
  have hmul := MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime
  have hoff := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd) hmul
  have hadd := MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hoff hc) hadd

def scope (dimension : ℕ) (pair : Recipe × List ℕ) : List ℕ :=
  pair.1.map (fun recipe => entry dimension (recipe, pair.2))

noncomputable def scopeComputableInPolyTime (dimension : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding recipeEncoding UnboundedParserMachine.natListEncoding)
      UnboundedParserMachine.natListEncoding (scope dimension) :=
  encodedListMapWithContextComputableInPolyTime entryEncoding finEncodingNatBool
    UnboundedParserMachine.natListEncoding (entry dimension) (entryComputableInPolyTime dimension)

def constraint {b : ℕ} (table : Fin b → Recipe) (dimension : ℕ)
    (c : BinaryInput.Unbounded.ConstraintData) : BinaryInput.Unbounded.ConstraintData :=
  (c.1, scope dimension (FiniteDataLookupMachine.lookup table [] c.1, c.2))

noncomputable def constraintComputableInPolyTime {b : ℕ} (table : Fin b → Recipe) (dimension : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding
      UnboundedParserMachine.constraintEncoding (constraint table dimension) := by
  have hn := productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
  have hs := productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
  have hr := MachineComposition.comp hn
    (FiniteDataLookupMachine.computableInPolyTime recipeEncoding .separator table [])
  have hscope := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hs)
    (scopeComputableInPolyTime dimension)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hscope

def domainConstraint (name dimension : ℕ) (columns : List ℕ) (x : ℕ) :
    BinaryInput.Unbounded.ConstraintData := (name, IndexShiftMachine.indices (columns, x * dimension))

noncomputable def domainComputableInPolyTime (name dimension : ℕ) (columns : List ℕ) :
    TM2ComputableInPolyTime finEncodingNatBool UnboundedParserMachine.constraintEncoding
      (domainConstraint name dimension columns) := by
  have hx := idComputableInPolyTime finEncodingNatBool
  have hd := constantEncodedComputableInPolyTime finEncodingNatBool finEncodingNatBool dimension
  have hmul := MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime
  have hoff := MachineComposition.comp (fanoutComputableInPolyTime false hx hd) hmul
  have hcols := constantEncodedComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding columns
  have hs := MachineComposition.comp (fanoutComputableInPolyTime false hcols hoff)
    IndexShiftMachine.indicesComputableInPolyTime
  have hn := constantEncodedComputableInPolyTime finEncodingNatBool finEncodingNatBool name
  exact fanoutComputableInPolyTime false hn hs

theorem scope_ofFn {a m : ℕ} (dimension : ℕ) (recipe : Fin a → ℕ × ℕ)
    (indices : Fin m → ℕ) (hbound : ∀ j, (recipe j).1 < m) :
    scope dimension (List.ofFn recipe, List.ofFn indices) =
      List.ofFn (fun j => indices ⟨(recipe j).1, hbound j⟩ * dimension + (recipe j).2) := by
  simp only [scope, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp [entry, hbound j]

end ImpDichotomy.Complexity.BlockScopeMachine
