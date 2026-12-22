import ImpDichotomy.Complexity.MachineInitialScopedInstance
import ImpDichotomy.Complexity.MachineListIndexOf
import ImpDichotomy.Complexity.MachineFiniteListEquality

/-! # Genuine fixed-palette classification of bounded-arity finite tables

The palette is fixed by the finite domain and the arity bound. Classification
compares actual row lists as sets, so row order and repetition are immaterial.
Arbitrary malformed or excessive-arity arrays have a total false-nullary
fallback; they never enlarge finite control or create a value-sized loop.
-/

namespace ImpDichotomy.Complexity.RelationPaletteMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R : ℕ}

abbrev Palette (D : Type) (R : ℕ) := (r : Fin (R+1)) × Finset (Fin r.val → D)

def fallback : Palette D R := ⟨⟨0,by omega⟩,∅⟩

noncomputable def enumeration : Palette D R ≃ Fin (Fintype.card (Palette D R)) := Fintype.equivFin _

noncomputable def language (D : Type) [Fintype D] (R : ℕ) : ImpDichotomy.Language D where
  relationCount := Fintype.card (Palette D R)
  arity r := ((enumeration (D := D) (R := R)).symm r).1.val
  table r := ((enumeration (D := D) (R := R)).symm r).2

noncomputable def rows (p : Palette D R) : List (List D) := p.2.toList.map List.ofFn

def entryEncoding := ProductMachine.encoding (singletonEncoding (Palette D R)) (ScopedTableMachine.constraintEncoding (D := D))

noncomputable def tableMatches (data : Palette D R × ScopedTableMachine.ConstraintData (D := D)) : Bool :=
  decide (data.1.1.val=data.2.1.length) && ListMembershipMachine.setEqual (data.2.2,rows data.1)

noncomputable def tableMatchesComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D) (R := R)) finEncodingBoolBool tableMatches := by
  have hp := productFirstTotalComputableInPolyTime (singletonEncoding (Palette D R)) (ScopedTableMachine.constraintEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding (Palette D R)) (ScopedTableMachine.constraintEncoding (D := D))
  have ha := MachineComposition.comp hp (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun p : Palette D R => p.1.val))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hn := MachineComposition.comp hs (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hlength := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hn) natEqualityComputableInPolyTime
  have hr := MachineComposition.comp hp (finiteInputFunctionComputableInPolyTime (ScopedTableMachine.tableEncoding (D := D)) .separator rows)
  have ht := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have heq := FiniteListEqualityMachine.computableInPolyTime (D := D)
  have hset := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hr)
    (ListMembershipMachine.setEqualComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D)) heq)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hlength hset)
    BooleanListMachine.andComputableInPolyTime

noncomputable def candidate (data : Palette D R × ScopedTableMachine.ConstraintData (D := D)) : Bool × Palette D R :=
  (tableMatches data,data.1)

noncomputable def candidateComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D) (R := R))
      (FindFirstMachine.resultEncoding (singletonEncoding (Palette D R))) candidate :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator tableMatchesComputableInPolyTime
    (productFirstTotalComputableInPolyTime (singletonEncoding (Palette D R)) (ScopedTableMachine.constraintEncoding (D := D)))

noncomputable def classify (raw : ScopedTableMachine.ConstraintData (D := D)) : Palette D R :=
  (FindFirstMachine.select Prod.fst (false,fallback)
    ((Finset.univ : Finset (Palette D R)).toList.map (fun p => candidate (p,raw)))).2.2

noncomputable def classifyComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (singletonEncoding (Palette D R)) classify := by
  let ep := singletonEncoding (Palette D R)
  let ec := ScopedTableMachine.constraintEncoding (D := D)
  let eb := FindFirstMachine.resultEncoding ep
  have hall := constantEncodedComputableInPolyTime ec (FoldMachine.listEncoding ep) (Finset.univ : Finset (Palette D R)).toList
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hall (idComputableInPolyTime ec))
    (encodedListMapWithContextComputableInPolyTime ep eb ec candidate candidateComputableInPolyTime)
  have hs := MachineComposition.comp hm (FindFirstMachine.computableInPolyTime eb (false,fallback) Prod.fst
    (productFirstTotalComputableInPolyTime finEncodingBoolBool ep))
  have hv := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool eb)
  exact MachineComposition.comp hv (productSecondTotalComputableInPolyTime finEncodingBoolBool ep)

noncomputable def name (raw : ScopedTableMachine.ConstraintData (D := D)) : ℕ := (enumeration (classify (R := R) raw)).val

noncomputable def nameComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) finEncodingNatBool (name (R := R)) := by
  have h := MachineComposition.comp (classifyComputableInPolyTime (D := D) (R := R))
    (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun p : Palette D R => (enumeration p).val))
  simpa only [Function.comp_def,name] using h

end ImpDichotomy.Complexity.RelationPaletteMachine
