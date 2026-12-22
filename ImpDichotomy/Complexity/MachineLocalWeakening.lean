import ImpDichotomy.Complexity.LocalWeakeningCatalogue
import ImpDichotomy.Complexity.MachineFiniteData

/-!
# Actual bounded-arity weakening dictionary and scope-substitution writer

The finite key includes the current domain at each local argument. It is
recognized by scanning the actual rows and dynamically looking up every
binary scope name. A finite emitted recipe contains only local positions;
the actual source names are copied by checked list indexing afterwards.
Neither the variable names nor input lists become finite control.
-/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Turing Computability MachineComposition LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {R m : ℕ}

def inputEncoding := ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D))
  (DomainTableMachine.encoding (D := D))

def profile (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D)) : List (Finset D) :=
  input.1.1.map (fun x => DomainTableMachine.lookup (x,input.2))

noncomputable def profileComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (D := D)) (DomainTableMachine.encoding (D := D)) profile := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hd := productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hd)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (DomainTableMachine.elementEncoding (D := D))
      (DomainTableMachine.encoding (D := D)) DomainTableMachine.lookup DomainTableMachine.lookupComputableInPolyTime)

def entryEncoding := ProductMachine.encoding (singletonEncoding (Data D R)) (inputEncoding (D := D))

noncomputable def keyMatches (input : Data D R×(ScopedTableMachine.ConstraintData (D := D)×List (Finset D))) : Bool :=
  RelationPaletteMachine.tableMatches (⟨input.1.1,input.1.2.2⟩,input.2.1) &&
    decide (profile input.2=List.ofFn input.1.2.1)

noncomputable def keyMatchesComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D) (R := R)) finEncodingBoolBool keyMatches := by
  let ek := singletonEncoding (Data D R)
  let ei := inputEncoding (D := D)
  have hk := productFirstTotalComputableInPolyTime ek ei
  have hi := productSecondTotalComputableInPolyTime ek ei
  have hp := MachineComposition.comp hk (finiteInputFunctionComputableInPolyTime
    (singletonEncoding (RelationPaletteMachine.Palette D R)) (RelationPaletteMachine.fallback (D := D) (R := R))
    (fun data : Data D R => (⟨data.1,data.2.2⟩ : RelationPaletteMachine.Palette D R)))
  have hc := MachineComposition.comp hi (productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hc)
    (RelationPaletteMachine.tableMatchesComputableInPolyTime (D := D) (R := R))
  have ha := MachineComposition.comp hi (profileComputableInPolyTime (D := D))
  have hb := MachineComposition.comp hk (finiteInputFunctionComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) .separator (fun data : Data D R => List.ofFn data.2.1))
  have he := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb)
    (FiniteListEqualityMachine.computableInPolyTime (D := Finset D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht he)
    BooleanListMachine.andComputableInPolyTime

noncomputable def candidate (input : Data D R×(ScopedTableMachine.ConstraintData (D := D)×List (Finset D))) : Bool×Data D R :=
  (keyMatches input,input.1)

noncomputable def candidateComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D) (R := R))
      (FindFirstMachine.resultEncoding (singletonEncoding (Data D R))) candidate :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator keyMatchesComputableInPolyTime
    (productFirstTotalComputableInPolyTime (singletonEncoding (Data D R)) (inputEncoding (D := D)))

noncomputable def classify (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D)) : Data D R :=
  (FindFirstMachine.select Prod.fst (false,fallback)
    ((Finset.univ : Finset (Data D R)).toList.map (fun data => candidate (data,input)))).2.2

noncomputable def classifyComputableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (D := D)) (singletonEncoding (Data D R)) classify := by
  let ek := singletonEncoding (Data D R)
  let ei := inputEncoding (D := D)
  let eb := FindFirstMachine.resultEncoding ek
  have hall := constantEncodedComputableInPolyTime ei (FoldMachine.listEncoding ek) (Finset.univ : Finset (Data D R)).toList
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hall (idComputableInPolyTime ei))
    (encodedListMapWithContextComputableInPolyTime ek eb ei candidate candidateComputableInPolyTime)
  have hs := MachineComposition.comp hm (FindFirstMachine.computableInPolyTime eb (false,fallback) Prod.fst
    (productFirstTotalComputableInPolyTime finEncodingBoolBool ek))
  have hv := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool eb)
  exact MachineComposition.comp hv (productSecondTotalComputableInPolyTime finEncodingBoolBool ek)

def position (input : ℕ×List ℕ) : ℕ := input.2[input.1]?.getD 0

noncomputable def positionComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool FiniteSupportMachine.encoding) finEncodingNatBool position :=
  MachineComposition.comp (MachineComposition.comp
    (productSwapComputableInPolyTime finEncodingNatBool FiniteSupportMachine.encoding)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)) (optionGetDComputableInPolyTime finEncodingNatBool 0)

def subscope (input : List ℕ×List ℕ) : List ℕ := input.1.map (fun i => position (i,input.2))

noncomputable def subscopeComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding FiniteSupportMachine.encoding FiniteSupportMachine.encoding)
      FiniteSupportMachine.encoding subscope :=
  encodedListMapWithContextComputableInPolyTime finEncodingNatBool finEncodingNatBool FiniteSupportMachine.encoding
    position positionComputableInPolyTime

def instantiate (input : ScopedTableMachine.ConstraintData (D := D)×List ℕ) : ScopedTableMachine.ConstraintData (D := D) :=
  (subscope (input.1.1,input.2),input.1.2)

noncomputable def instantiateComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D)) FiniteSupportMachine.encoding)
      (ScopedTableMachine.constraintEncoding (D := D)) instantiate := by
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) FiniteSupportMachine.encoding
  have hs := productSecondTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) FiniteSupportMachine.encoding
  have hp := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have ht := MachineComposition.comp hc (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  have hn := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hs) subscopeComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hn ht

noncomputable def write (w : (Fin m→D)→D)
    (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D)) :
    List (ScopedTableMachine.ConstraintData (D := D)) :=
  (LocalWeakeningCatalogue.writeStrict w (classify (R := R) input)).map (fun recipe => instantiate (recipe,input.1.1))

noncomputable def computableInPolyTime (w : (Fin m→D)→D) :
    TM2ComputableInPolyTime (inputEncoding (D := D))
      (PartitionEdgeMachine.constraintsEncoding (D := D)) (write (R := R) w) := by
  have hk := classifyComputableInPolyTime (D := D) (R := R)
  have he := MachineComposition.comp hk (finiteInputFunctionComputableInPolyTime
    (PartitionEdgeMachine.constraintsEncoding (D := D)) .separator (LocalWeakeningCatalogue.writeStrict w))
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hs)
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
      (ScopedTableMachine.constraintEncoding (D := D)) FiniteSupportMachine.encoding instantiate instantiateComputableInPolyTime)

end ImpDichotomy.Complexity.LocalWeakeningMachine
