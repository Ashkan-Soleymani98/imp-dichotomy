import ImpDichotomy.Complexity.MachinePPBlocks
import ImpDichotomy.Complexity.MachineIndexShift

/-! # Actual ordered pp-boundary equality construction -/

namespace ImpDichotomy.Complexity.PPExpansionMachine

open Turing Computability MachineComposition

abbrev BoundaryContext := List ℕ × ℕ
def boundaryContextEncoding : FinEncoding BoundaryContext :=
  ProductMachine.encoding UnboundedParserMachine.natListEncoding finEncodingNatBool

def boundaryEntry (equalityName : ℕ) (pair : ℕ × (ℕ × BoundaryContext)) :
    BinaryInput.Unbounded.ConstraintData :=
  (equalityName, [pair.2.2.1[pair.2.1]?.getD 0, pair.2.2.2 + pair.1])

noncomputable def boundaryEntryComputableInPolyTime (equalityName : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool boundaryContextEncoding))
      UnboundedParserMachine.constraintEncoding (boundaryEntry equalityName) := by
  let ei := ProductMachine.encoding finEncodingNatBool boundaryContextEncoding
  let ein := ProductMachine.encoding finEncodingNatBool ei
  have hv := productFirstTotalComputableInPolyTime finEncodingNatBool ei
  have hr := productSecondTotalComputableInPolyTime finEncodingNatBool ei
  have hi := MachineComposition.comp hr (productFirstTotalComputableInPolyTime finEncodingNatBool boundaryContextEncoding)
  have hc := MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingNatBool boundaryContextEncoding)
  have hs := MachineComposition.comp hc
    (productFirstTotalComputableInPolyTime UnboundedParserMachine.natListEncoding finEncodingNatBool)
  have hn := MachineComposition.comp hc
    (productSecondTotalComputableInPolyTime UnboundedParserMachine.natListEncoding finEncodingNatBool)
  have hget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hi)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  have hleft := MachineComposition.comp hget (optionGetDComputableInPolyTime finEncodingNatBool 0)
  have hadd := MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime
  have hright := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hv) hadd
  have hls := MachineComposition.comp hleft (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have hrs := MachineComposition.comp hright (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  have hscope := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hls hrs)
    (FoldMachine.appendComputableInPolyTime finEncodingNatBool)
  have hname := constantEncodedComputableInPolyTime ein finEncodingNatBool equalityName
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hname hscope

def boundary (equalityName : ℕ) (pair : List ℕ × BoundaryContext) :
    List BinaryInput.Unbounded.ConstraintData :=
  IndexedContextMapMachine.mapFrom (boundaryEntry equalityName) pair.2 0 pair.1

noncomputable def boundaryComputableInPolyTime (equalityName : ℕ) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding UnboundedParserMachine.natListEncoding boundaryContextEncoding)
      UnboundedParserMachine.constraintListEncoding (boundary equalityName) :=
  IndexedContextMapMachine.computableInPolyTime finEncodingNatBool UnboundedParserMachine.constraintEncoding
    boundaryContextEncoding (boundaryEntry equalityName) (boundaryEntryComputableInPolyTime equalityName)

theorem mapFrom_ofFn {A B C : Type} {m : ℕ} (f : A × (ℕ × C) → B)
    (context : C) (start : ℕ) (values : Fin m → A) :
    IndexedContextMapMachine.mapFrom f context start (List.ofFn values) =
      List.ofFn (fun j => f (values j, (start + j.val, context))) := by
  induction m generalizing start with
  | zero => simp [IndexedContextMapMachine.mapFrom]
  | succ m ih =>
    simp only [List.ofFn_succ, IndexedContextMapMachine.mapFrom, ih]
    congr 1
    apply congrArg List.ofFn
    funext j
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem boundary_ofFn {m : ℕ} (equalityName offset : ℕ)
    (scope free : Fin m → ℕ) :
    boundary equalityName (List.ofFn free, (List.ofFn scope, offset)) =
      List.ofFn (fun j => (equalityName, [scope j, offset + free j])) := by
  simp only [boundary, mapFrom_ofFn]
  congr 1
  funext j
  simp [boundaryEntry]

end ImpDichotomy.Complexity.PPExpansionMachine
