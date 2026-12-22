import ImpDichotomy.Complexity.RelationPaletteCorrectness

/-! # Actual active-variable renumbering into a fixed relation palette

Every raw array has a total polynomial-time image. Active labels are sorted
and deduplicated. A malformed constraint is replaced by a false nullary;
well-formed constraints use actual binary-index lookups in the active list.
Thus inactive ambient domain slots never become activeIndices of the new input.
-/

namespace ImpDichotomy.Complexity.ScopedPaletteMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R : ℕ}

def contextEncoding := FiniteSupportMachine.encoding
def constraintInputEncoding := ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D)) contextEncoding

def index (data : ℕ × List ℕ) : ℕ := (ListIndexOfMachine.indexOf (data.2,data.1)).2

noncomputable def indexComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool contextEncoding) finEncodingNatBool index :=
  MachineComposition.comp (MachineComposition.comp
    (productSwapComputableInPolyTime finEncodingNatBool contextEncoding) ListIndexOfMachine.natComputableInPolyTime)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)

def renumber (data : List ℕ × List ℕ) : List ℕ := data.1.map (fun i => index (i,data.2))

noncomputable def renumberComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding FiniteSupportMachine.encoding contextEncoding)
      FiniteSupportMachine.encoding renumber :=
  encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingNatBool contextEncoding index indexComputableInPolyTime

noncomputable def valid (data : ScopedTableMachine.ConstraintData (D := D) × List ℕ) : Bool :=
  RelationPaletteMachine.tableMatches (RelationPaletteMachine.classify (R := R) data.1,data.1) &&
    ListMembershipMachine.subset (data.1.1,data.2)

noncomputable def validComputableInPolyTime :
    TM2ComputableInPolyTime (constraintInputEncoding (D := D)) finEncodingBoolBool (valid (R := R)) := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) contextEncoding
  have hv := productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) contextEncoding
  have hp := MachineComposition.comp hc (RelationPaletteMachine.classifyComputableInPolyTime (R := R))
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hc)
    (RelationPaletteMachine.tableMatchesComputableInPolyTime (R := R))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hsub := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hv)
    (ListMembershipMachine.subsetComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hsub) BooleanListMachine.andComputableInPolyTime

noncomputable def candidate (data : ScopedTableMachine.ConstraintData (D := D) × List ℕ) : BinaryInput.Unbounded.ConstraintData :=
  (RelationPaletteMachine.name (R := R) data.1,renumber (data.1.1,data.2))

noncomputable def candidateComputableInPolyTime :
    TM2ComputableInPolyTime (constraintInputEncoding (D := D)) RawConstraintMachine.constraintEncoding (candidate (R := R)) := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) contextEncoding
  have hv := productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) contextEncoding
  have hn := MachineComposition.comp hc (RelationPaletteMachine.nameComputableInPolyTime (R := R))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hv) renumberComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hr

noncomputable def constraint (data : ScopedTableMachine.ConstraintData (D := D) × List ℕ) : BinaryInput.Unbounded.ConstraintData :=
  if valid (R := R) data then candidate (R := R) data
  else ((RelationPaletteMachine.enumeration (RelationPaletteMachine.fallback (D := D) (R := R))).val,[])

noncomputable def constraintComputableInPolyTime :
    TM2ComputableInPolyTime (constraintInputEncoding (D := D)) RawConstraintMachine.constraintEncoding (constraint (R := R)) :=
  ConditionalMachine.branchComputableInPolyTime (constraintInputEncoding (D := D)) RawConstraintMachine.constraintEncoding .separator
    validComputableInPolyTime candidateComputableInPolyTime
    (constantEncodedComputableInPolyTime (constraintInputEncoding (D := D)) RawConstraintMachine.constraintEncoding
      ((RelationPaletteMachine.enumeration (RelationPaletteMachine.fallback (D := D) (R := R))).val,[]))

def activeIndices (raw : ScopedInstanceMachine.Data (D := D)) : List ℕ := FiniteSupportMachine.normalize raw.1

noncomputable def activeIndicesComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) contextEncoding activeIndices :=
  MachineComposition.comp (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
    FiniteSupportMachine.normalizeComputableInPolyTime

def domainAt (data : ℕ × List (Finset D)) : Finset D := DomainTableMachine.lookup data

noncomputable def domainAtComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))
      (DomainTableMachine.elementEncoding (D := D)) domainAt := DomainTableMachine.lookupComputableInPolyTime

noncomputable def ordinary (raw : ScopedInstanceMachine.Data (D := D)) : ArcPassMachine.Context (D := D) :=
  (raw.2.2.map (fun c => constraint (R := R) (c,activeIndices raw)),
    (activeIndices raw).map (fun i => domainAt (i,raw.2.1)))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (ArcPassMachine.encoding (D := D)) (ordinary (R := R)) := by
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hv := activeIndicesComputableInPolyTime (D := D)
  have hcs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hv)
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
      RawConstraintMachine.constraintEncoding contextEncoding (constraint (R := R)) constraintComputableInPolyTime)
  have hds := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hd)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (DomainTableMachine.elementEncoding (D := D))
      (DomainTableMachine.encoding (D := D)) domainAt domainAtComputableInPolyTime)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hcs hds

end ImpDichotomy.Complexity.ScopedPaletteMachine
