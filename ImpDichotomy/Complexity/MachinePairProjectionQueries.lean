import ImpDichotomy.Complexity.MachineScopePins
import ImpDichotomy.Complexity.MachineListProduct
import ImpDichotomy.Complexity.MachineFiniteNatDispatch
import ImpDichotomy.Complexity.MachineComponentRecipes

/-! # Actual local pair projection queries and component recipes

The pinned-CSP program is an explicit actual machine certificate on a pin
list and a stack-held context. Every local assignment pair is enumerated,
pins retain all overlaps and conflicts, and each answer becomes one graph
edge bit. A fixed finite dispatch chooses the correct local graph size.
This is an intermediate compiler: it does not assume that the eventual
pinned-CSP decision algorithm has already been constructed.
-/

namespace ImpDichotomy.Complexity.PairProjectionMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D Q : Type} [Fintype D] {k n d : ℕ}

abbrev ScopePair := List ℕ × List ℕ
abbrev Coordinate := SparseQueryMachine.DomainCoordinate D
abbrev scopeEncoding := FiniteSupportMachine.encoding
abbrev coordinateEncoding := SparseQueryMachine.domainCoordinateEncoding (D := D)

def scopePairEncoding : FinEncoding ScopePair := ProductMachine.encoding scopeEncoding scopeEncoding

def coordinatePairEncoding : FinEncoding (Coordinate (D := D) × Coordinate (D := D)) :=
  ProductMachine.encoding (coordinateEncoding (D := D)) (coordinateEncoding (D := D))

def coordinatePairs (domain : D ≃ Fin k) (d : ℕ) (scopes : ScopePair) : List (Coordinate (D := D) × Coordinate (D := D)) :=
  (IndicatorCoordinateMachine.coordinatesForScope domain d scopes.1).product
    (IndicatorCoordinateMachine.coordinatesForScope domain d scopes.2)

noncomputable def coordinatePairsComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) :
    TM2ComputableInPolyTime scopePairEncoding (FoldMachine.listEncoding (coordinatePairEncoding (D := D)))
      (coordinatePairs domain d) := by
  have hl := MachineComposition.comp (productFirstTotalComputableInPolyTime scopeEncoding scopeEncoding)
    (IndicatorCoordinateMachine.coordinatesForScopeComputableInPolyTime domain d)
  have hr := MachineComposition.comp (productSecondTotalComputableInPolyTime scopeEncoding scopeEncoding)
    (IndicatorCoordinateMachine.coordinatesForScopeComputableInPolyTime domain d)
  simpa only [Function.comp_def,coordinatePairs] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr)
    (ListProductMachine.computableInPolyTime (coordinateEncoding (D := D)) (coordinateEncoding (D := D)))

def answer (solver : List (ℕ × D) × Q → Bool) (pair : (Coordinate (D := D) × Coordinate (D := D)) × Q) : Bool :=
  solver (ScopePinMachine.pairPins pair.1,pair.2)

noncomputable def answerComputableInPolyTime (eq : FinEncoding Q) (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding (coordinatePairEncoding (D := D)) eq) finEncodingBoolBool
      (answer solver) := by
  have hp := MachineComposition.comp (productFirstTotalComputableInPolyTime (coordinatePairEncoding (D := D)) eq)
    ScopePinMachine.pairComputableInPolyTime
  have hc := productSecondTotalComputableInPolyTime (coordinatePairEncoding (D := D)) eq
  simpa only [Function.comp_def,answer] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hc) hsolver

def bits (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool) (pair : ScopePair × Q) : List Bool :=
  (coordinatePairs domain d pair.1).map (fun coordinates => answer solver (coordinates,pair.2))

noncomputable def bitsComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) (eq : FinEncoding Q)
    (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding scopePairEncoding eq) (FoldMachine.listEncoding finEncodingBoolBool)
      (bits domain d solver) := by
  have hs := productFirstTotalComputableInPolyTime scopePairEncoding eq
  have hc := productSecondTotalComputableInPolyTime scopePairEncoding eq
  have hp := MachineComposition.comp hs (coordinatePairsComputableInPolyTime domain d)
  have hm := encodedListMapWithContextComputableInPolyTime (coordinatePairEncoding (D := D)) finEncodingBoolBool eq
    (answer solver) (answerComputableInPolyTime eq solver hsolver)
  simpa only [Function.comp_def,bits] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hc) hm

def leftSize (pair : ScopePair × Q) : ℕ := pair.1.1.length

def rightSize (pair : ScopePair × Q) : ℕ := pair.1.2.length

noncomputable def leftSizeComputableInPolyTime (eq : FinEncoding Q) :
    TM2ComputableInPolyTime (ProductMachine.encoding scopePairEncoding eq) finEncodingNatBool (leftSize (Q := Q)) := by
  have hs := MachineComposition.comp (productFirstTotalComputableInPolyTime scopePairEncoding eq)
    (productFirstTotalComputableInPolyTime scopeEncoding scopeEncoding)
  simpa only [Function.comp_def,leftSize] using MachineComposition.comp hs
    (ListLengthMachine.computableInPolyTime finEncodingNatBool)

noncomputable def rightSizeComputableInPolyTime (eq : FinEncoding Q) :
    TM2ComputableInPolyTime (ProductMachine.encoding scopePairEncoding eq) finEncodingNatBool (rightSize (Q := Q)) := by
  have hs := MachineComposition.comp (productFirstTotalComputableInPolyTime scopePairEncoding eq)
    (productSecondTotalComputableInPolyTime scopeEncoding scopeEncoding)
  simpa only [Function.comp_def,rightSize] using MachineComposition.comp hs
    (ListLengthMachine.computableInPolyTime finEncodingNatBool)

noncomputable def fixedRecipes (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool)
    (s t : ℕ) (pair : ScopePair × Q) : List ComponentRecipeMachine.Recipe :=
  ComponentRecipeMachine.fromBits (k^s) (k^t) (bits domain d solver pair)

noncomputable def fixedRecipesComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) (eq : FinEncoding Q)
    (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) (s t : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding scopePairEncoding eq) ComponentRecipeMachine.outputEncoding
      (fixedRecipes domain d solver s t) := by
  simpa only [Function.comp_def,fixedRecipes] using MachineComposition.comp
    (bitsComputableInPolyTime domain d eq solver hsolver)
    (ComponentRecipeMachine.fromListComputableInPolyTime (k^s) (k^t))

noncomputable def recipes (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool) :
    ScopePair × Q → List ComponentRecipeMachine.Recipe :=
  FiniteNatDispatchMachine.select leftSize (fun s =>
    FiniteNatDispatchMachine.select rightSize (fixedRecipes domain d solver s) [] d) [] d

noncomputable def recipesComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) (eq : FinEncoding Q)
    (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding scopePairEncoding eq) ComponentRecipeMachine.outputEncoding
      (recipes domain d solver) := by
  let ein := ProductMachine.encoding scopePairEncoding eq
  have hleft := leftSizeComputableInPolyTime eq
  have hright := rightSizeComputableInPolyTime eq
  have hinner (s : ℕ) := FiniteNatDispatchMachine.computableInPolyTime ein ComponentRecipeMachine.outputEncoding
    ProductMachine.Symbol.separator rightSize hright (fixedRecipes domain d solver s) []
    (fun t => fixedRecipesComputableInPolyTime domain d eq solver hsolver s t) d
  exact FiniteNatDispatchMachine.computableInPolyTime ein ComponentRecipeMachine.outputEncoding
    ProductMachine.Symbol.separator leftSize hleft
    (fun s => FiniteNatDispatchMachine.select rightSize (fixedRecipes domain d solver s) [] d) [] hinner d

omit [Fintype D] in
theorem recipes_of_bounded (domain : D ≃ Fin k) (d : ℕ) (solver : List (ℕ × D) × Q → Bool)
    (pair : ScopePair × Q) (hl:pair.1.1.length≤d) (hr:pair.1.2.length≤d) :
    recipes domain d solver pair = ComponentRecipeMachine.fromBits (k^pair.1.1.length) (k^pair.1.2.length)
      (bits domain d solver pair) := by
  rw [recipes,FiniteNatDispatchMachine.select_of_le _ _ _ _ pair hl,
    FiniteNatDispatchMachine.select_of_le _ _ _ _ pair hr]
  rfl

end ImpDichotomy.Complexity.PairProjectionMachine
