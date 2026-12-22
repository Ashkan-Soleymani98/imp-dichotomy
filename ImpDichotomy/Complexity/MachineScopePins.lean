import ImpDichotomy.Complexity.MachineIndicatorCoordinates
import ImpDichotomy.Complexity.MachineNumberedPins

/-! # Actual pin-list construction from stack-held local coordinates

An indexed scan over the supplied domain values looks up each variable in
the supplied scope. Domain values are copied directly, including when the
carrier is empty. Pair pins are concatenated literally, preserving repeated
variables and conflicts on overlapping scopes.
-/

namespace ImpDichotomy.Complexity.ScopePinMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {n d : ℕ}

abbrev scopeEncoding := FiniteSupportMachine.encoding
abbrev coordinateEncoding := SparseQueryMachine.domainCoordinateEncoding (D := D)

def entry (pair : D × (ℕ × List ℕ)) : ℕ × D :=
  (pair.2.2[pair.2.1]?.getD 0,pair.1)

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding D)
      (ProductMachine.encoding finEncodingNatBool scopeEncoding)) (NumberedPinMachine.pinEncoding (D := D)) entry := by
  let ec := ProductMachine.encoding finEncodingNatBool scopeEncoding
  have hv := productFirstTotalComputableInPolyTime (singletonEncoding D) ec
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding D) ec
  have hi := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool scopeEncoding)
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool scopeEncoding)
  have hlook := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hi)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  have hget := MachineComposition.comp hlook (optionGetDComputableInPolyTime finEncodingNatBool 0)
  simpa only [Function.comp_def,entry,ec] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hget hv

def pins (coordinate : SparseQueryMachine.DomainCoordinate D) : List (ℕ × D) :=
  IndexedContextMapMachine.mapFrom entry coordinate.1 0 coordinate.2

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (coordinateEncoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D)) pins := by
  have hm := IndexedContextMapMachine.computableInPolyTime (singletonEncoding D) (NumberedPinMachine.pinEncoding (D := D))
    scopeEncoding entry entryComputableInPolyTime
  simpa only [Function.comp_def,pins] using MachineComposition.comp
    (productSwapComputableInPolyTime scopeEncoding (LabeledPolynomialMachine.valuesEncoding (D := D))) hm

def pairPins (pair : SparseQueryMachine.DomainCoordinate D × SparseQueryMachine.DomainCoordinate D) : List (ℕ × D) :=
  pins pair.1 ++ pins pair.2

noncomputable def pairComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (coordinateEncoding (D := D)) (coordinateEncoding (D := D)))
      (NumberedPinMachine.pinsEncoding (D := D)) pairPins := by
  have hl := MachineComposition.comp (productFirstTotalComputableInPolyTime (coordinateEncoding (D := D))
    (coordinateEncoding (D := D))) computableInPolyTime
  have hr := MachineComposition.comp (productSecondTotalComputableInPolyTime (coordinateEncoding (D := D))
    (coordinateEncoding (D := D))) computableInPolyTime
  simpa only [Function.comp_def,pairPins] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr)
    (FoldMachine.appendComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))

omit [Fintype D] in
theorem pins_coordinateData (S : SmallSupport (Fin n) d) (a : S.val → D) :
    pins (SparseQueryMachine.domainCoordinateData S a) =
      (scopePins S.val (finiteScopeIndex S.val) a).map (fun p => (p.1.val,p.2)) := by
  unfold pins SparseQueryMachine.domainCoordinateData
  rw [RationalRowMachine.mapFrom_ofFn]
  unfold scopePins
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [entry,SparseQueryMachine.supportData]

omit [Fintype D] in
theorem pairPins_coordinateData (S T : SmallSupport (Fin n) d) (a : S.val → D) (b : T.val → D) :
    pairPins (SparseQueryMachine.domainCoordinateData S a,SparseQueryMachine.domainCoordinateData T b) =
      (pairScopePins S.val T.val (finiteScopeIndex S.val) (finiteScopeIndex T.val) a b).map
        (fun p => (p.1.val,p.2)) := by
  rw [pairPins,pins_coordinateData,pins_coordinateData,pairScopePins,List.map_append]

end ImpDichotomy.Complexity.ScopePinMachine
