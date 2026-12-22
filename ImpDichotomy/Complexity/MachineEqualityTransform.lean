import ImpDichotomy.Complexity.MachineEqualityMerge
import ImpDichotomy.Complexity.MachineSingletonSplit

/-!
# Actual raw equality elimination and scope renaming

The complete program splits original constraints from equality edges,
initializes labels from explicit declarations, merges all edges, and
renames every original scoped position. Names, declarations, false
nullaries and repeated positions are retained; the ignored CSP query is
replaced by the zero query. No numeric count is stored in finite control.
-/

namespace ImpDichotomy.Complexity.EqualityTransformMachine

open Turing Computability MachineComposition

def edge (c : BinaryInput.Unbounded.ConstraintData) : EqualityMergeMachine.Edge :=
  (c.2[0]?.getD 0, c.2[1]?.getD 0)

def edges (offset : ℕ) (c : BinaryInput.Unbounded.ConstraintData) : List EqualityMergeMachine.Edge :=
  if SingletonSplitMachine.isOriginal offset c then [] else [edge c]

noncomputable def scopeIndexComputableInPolyTime (index : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding finEncodingNatBool
      (fun c : BinaryInput.Unbounded.ConstraintData => c.2[index]?.getD 0) := by
  have hs := productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
  have hi := constantEncodedComputableInPolyTime UnboundedParserMachine.constraintEncoding finEncodingNatBool index
  have hget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hi)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  exact MachineComposition.comp hget (optionGetDComputableInPolyTime finEncodingNatBool 0)

noncomputable def edgeComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding EqualityMergeMachine.edgeEncoding edge :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (scopeIndexComputableInPolyTime 0) (scopeIndexComputableInPolyTime 1)

noncomputable def edgesComputableInPolyTime (offset : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding
      (FoldMachine.listEncoding EqualityMergeMachine.edgeEncoding) (edges offset) := by
  have hnil := constantEncodedComputableInPolyTime UnboundedParserMachine.constraintEncoding
    (FoldMachine.listEncoding EqualityMergeMachine.edgeEncoding) []
  have hs := MachineComposition.comp edgeComputableInPolyTime
    (FoldMachine.singletonComputableInPolyTime EqualityMergeMachine.edgeEncoding)
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator
    (SingletonSplitMachine.isOriginalComputableInPolyTime offset) hnil hs

noncomputable def declarationAdapter :
    TM2ComputableInPolyTime UnboundedParserMachine.declarationEncoding UnitVectorMachine.columnsEncoding id := by
  have hunit := constantEncodedComputableInPolyTime PrefixParserMachine.unitEncoding (singletonEncoding Unit) ()
  have hm := encodedListMapComputableInPolyTime PrefixParserMachine.unitEncoding (singletonEncoding Unit)
    (fun _ : Unit => ()) hunit
  have hidentity : (fun _ : Unit => ()) = id := by funext u; cases u; rfl
  have hmapIdentity : (List.map (id : Unit → Unit)) = id := by
    funext xs
    exact List.map_id xs
  simpa only [hidentity, hmapIdentity] using hm

def scope (pair : List ℕ × List ℕ) : List ℕ :=
  pair.1.map (fun index => EqualityMergeMachine.read pair.2 index)

noncomputable def scopeComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.natListEncoding EqualityMergeMachine.labelEncoding)
      UnboundedParserMachine.natListEncoding scope := by
  have hr := MachineComposition.comp
    (productSwapComputableInPolyTime finEncodingNatBool EqualityMergeMachine.labelEncoding)
    EqualityMergeMachine.readComputableInPolyTime
  exact encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingNatBool
    EqualityMergeMachine.labelEncoding (fun pair : ℕ × List ℕ => EqualityMergeMachine.read pair.2 pair.1) hr

def constraint (pair : BinaryInput.Unbounded.ConstraintData × List ℕ) : BinaryInput.Unbounded.ConstraintData :=
  (pair.1.1, scope (pair.1.2, pair.2))

noncomputable def constraintComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.constraintEncoding EqualityMergeMachine.labelEncoding)
      UnboundedParserMachine.constraintEncoding constraint := by
  have hc := productFirstTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding EqualityMergeMachine.labelEncoding
  have hl := productSecondTotalComputableInPolyTime UnboundedParserMachine.constraintEncoding EqualityMergeMachine.labelEncoding
  have hn := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hl) scopeComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hm

def constraints (pair : List BinaryInput.Unbounded.ConstraintData × List ℕ) : List BinaryInput.Unbounded.ConstraintData :=
  pair.1.map (fun c => constraint (c, pair.2))

noncomputable def constraintsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding UnboundedParserMachine.constraintListEncoding EqualityMergeMachine.labelEncoding)
      UnboundedParserMachine.constraintListEncoding constraints :=
  encodedListMapWithContextComputableInPolyTime UnboundedParserMachine.constraintEncoding UnboundedParserMachine.constraintEncoding
    EqualityMergeMachine.labelEncoding constraint constraintComputableInPolyTime

def transform (offset : ℕ) (raw : BinaryInput.Unbounded.InputData) : BinaryInput.Unbounded.InputData :=
  let originals := raw.2.1.flatMap (SingletonSplitMachine.originals offset)
  let equalities := raw.2.1.flatMap (edges offset)
  let labels := EqualityMergeMachine.labels (raw.1, equalities)
  (raw.1, (constraints (originals, labels), []))

noncomputable def computableInPolyTime (offset : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding UnboundedParserMachine.inputEncoding (transform offset) := by
  let ein := UnboundedParserMachine.inputEncoding
  let ed := UnboundedParserMachine.declarationEncoding
  let ec := UnboundedParserMachine.constraintListEncoding
  let et := UnboundedParserMachine.termListEncoding
  have hd := productFirstTotalComputableInPolyTime ed (ProductMachine.encoding ec et)
  have hb := productSecondTotalComputableInPolyTime ed (ProductMachine.encoding ec et)
  have hc := MachineComposition.comp hb (productFirstTotalComputableInPolyTime ec et)
  have ho := MachineComposition.comp hc (ListFlattenMachine.flatMapComputableInPolyTime
    UnboundedParserMachine.constraintEncoding UnboundedParserMachine.constraintEncoding
    (SingletonSplitMachine.originals offset) (SingletonSplitMachine.originalsComputableInPolyTime offset))
  have he := MachineComposition.comp hc (ListFlattenMachine.flatMapComputableInPolyTime
    UnboundedParserMachine.constraintEncoding EqualityMergeMachine.edgeEncoding
    (edges offset) (edgesComputableInPolyTime offset))
  have hcols := MachineComposition.comp hd declarationAdapter
  have hl := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols he)
    EqualityMergeMachine.computableInPolyTime
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ho hl)
    constraintsComputableInPolyTime
  have hz := constantEncodedComputableInPolyTime ein et []
  have hbody := fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hz
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hbody

end ImpDichotomy.Complexity.EqualityTransformMachine
