import ImpDichotomy.Complexity.MachineScopedProjection
import ImpDichotomy.Complexity.MachineFiniteListEquality

/-!
# Actual comparison of current-domain scoped weakenings

The candidate scope must be contained in the old scope. The old table is
restricted to current domains and projected to that scope, then every
actual resulting row is checked against the candidate table. Projection,
domain lookup and row-set comparisons all scan actual stack words.
-/

namespace ImpDichotomy.Complexity.ScopedWeakeningMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Input := ScopedTableMachine.ConstraintData (D := D)×
  (ScopedTableMachine.ConstraintData (D := D)×List (Finset D))
def encoding := ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D))
  (ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D)))

def weaker (data : Input (D := D)) : Bool :=
  ListMembershipMachine.subset (data.1.1,data.2.1.1) &&
    ListMembershipMachine.subset
      (ScopedProjectionMachine.rows (data.2.1,(data.2.2,data.1.1)),data.1.2)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool weaker := by
  let ec := ScopedTableMachine.constraintEncoding (D := D)
  let ed := DomainTableMachine.encoding (D := D)
  let et := ProductMachine.encoding ec ed
  have hw := productFirstTotalComputableInPolyTime ec et
  have ht := productSecondTotalComputableInPolyTime ec et
  have hs := MachineComposition.comp ht (productFirstTotalComputableInPolyTime ec ed)
  have hd := MachineComposition.comp ht (productSecondTotalComputableInPolyTime ec ed)
  have hws := MachineComposition.comp hw (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hss := MachineComposition.comp hs (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hwt := MachineComposition.comp hw (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hscope := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hws hss)
    (ListMembershipMachine.subsetComputableInPolyTime finEncodingNatBool natEqualityComputableInPolyTime)
  have hproject := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hws))
    (ScopedProjectionMachine.rowsComputableInPolyTime (D := D))
  have hrows := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hproject hwt)
    (ListMembershipMachine.subsetComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D))
      (FiniteListEqualityMachine.computableInPolyTime (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hscope hrows)
    BooleanListMachine.andComputableInPolyTime

def swap (data : Input (D := D)) : Input (D := D) := (data.2.1,(data.1,data.2.2))

noncomputable def swapComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (encoding (D := D)) swap := by
  let ec := ScopedTableMachine.constraintEncoding (D := D)
  let ed := DomainTableMachine.encoding (D := D)
  let et := ProductMachine.encoding ec ed
  have hw := productFirstTotalComputableInPolyTime ec et
  have ht := productSecondTotalComputableInPolyTime ec et
  have hs := MachineComposition.comp ht (productFirstTotalComputableInPolyTime ec ed)
  have hd := MachineComposition.comp ht (productSecondTotalComputableInPolyTime ec ed)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hs
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hd)

def equivalent (data : Input (D := D)) : Bool := weaker data && weaker (swap data)

noncomputable def equivalentComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool equivalent :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator computableInPolyTime
    (MachineComposition.comp swapComputableInPolyTime computableInPolyTime))
    BooleanListMachine.andComputableInPolyTime

theorem weaker_eq_true (data : Input (D := D)) : weaker data=true ↔
    (∀x∈data.1.1,x∈data.2.1.1) ∧
    ∀row∈ScopedProjectionMachine.rows (data.2.1,(data.2.2,data.1.1)),row∈data.1.2 := by
  simp only [weaker,Bool.and_eq_true,ListMembershipMachine.subset_eq_true]

end ImpDichotomy.Complexity.ScopedWeakeningMachine
