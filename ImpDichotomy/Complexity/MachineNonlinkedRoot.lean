import ImpDichotomy.Complexity.MachineLinkedPinnedQueries

/-! # Actual first occurring root with a missing linked value pair

Only names occurring in actual constraint scopes are scanned. Declared unused
variables do not create artificial missing pairs. The finite D×D alphabet is
fixed program data; every component is computed by the actual bounded machine.
-/

namespace ImpDichotomy.Complexity.NonlinkedRootMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

def pairEncoding := ProductMachine.encoding (singletonEncoding D) (singletonEncoding D)
def contextEncoding := ProductMachine.encoding finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
def testEncoding := ProductMachine.encoding (pairEncoding (D := D)) (contextEncoding (D := D))
def selectedEncoding := ProductMachine.encoding finEncodingBoolBool finEncodingNatBool

def domainAt (data : ℕ×ScopedInstanceMachine.Data (D := D)) : Finset D :=
  DomainTableMachine.lookup (data.1,data.2.2.1)

noncomputable def domainAtComputableInPolyTime :
    TM2ComputableInPolyTime (contextEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D)) domainAt := by
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
  have hr := productSecondTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd)
    (DomainTableMachine.lookupComputableInPolyTime (D := D))

noncomputable def missing (data : (D×D)×(ℕ×ScopedInstanceMachine.Data (D := D))) : Bool :=
  decide (data.1.1∈domainAt data.2) && (decide (data.1.2∈domainAt data.2) &&
    decide (data.1.2∉DomainTableMachine.lookup (data.2.1,
      LinkedComponentMachine.component (data.2.2,(data.2.1,data.1.1)))))

noncomputable def missingComputableInPolyTime :
    TM2ComputableInPolyTime (testEncoding (D := D)) finEncodingBoolBool missing := by
  let ep := pairEncoding (D := D)
  let ec := contextEncoding (D := D)
  have hpair := productFirstTotalComputableInPolyTime ep ec
  have hctx := productSecondTotalComputableInPolyTime ep ec
  have ha := MachineComposition.comp hpair (productFirstTotalComputableInPolyTime (singletonEncoding D) (singletonEncoding D))
  have hb := MachineComposition.comp hpair (productSecondTotalComputableInPolyTime (singletonEncoding D) (singletonEncoding D))
  have hx := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D)))
  have hr := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D)))
  have hold := MachineComposition.comp hctx (domainAtComputableInPolyTime (D := D))
  have hcomponent := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx ha))
    (LinkedComponentMachine.computableInPolyTime (D := D))
  have hreach := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hcomponent)
    (DomainTableMachine.lookupComputableInPolyTime (D := D))
  have hmem := FinitePredicateMachine.computableInPolyTime
    (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.elementEncoding (D := D)))
    (fun pair : D×Finset D => decide (pair.1∈pair.2))
  have hnonmem := FinitePredicateMachine.computableInPolyTime
    (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.elementEncoding (D := D)))
    (fun pair : D×Finset D => decide (pair.1∉pair.2))
  have hma := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hold) hmem
  have hmb := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hold) hmem
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hreach) hnonmem
  have hright := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmb hm)
    BooleanListMachine.andComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hma hright)
    BooleanListMachine.andComputableInPolyTime

noncomputable def hasMissing (data : ℕ×ScopedInstanceMachine.Data (D := D)) : Bool :=
  (Finset.univ : Finset (D×D)).toList.any (fun pair => missing (pair,data))

noncomputable def hasMissingComputableInPolyTime :
    TM2ComputableInPolyTime (contextEncoding (D := D)) finEncodingBoolBool hasMissing := by
  have hpairs := constantEncodedComputableInPolyTime (contextEncoding (D := D))
    (FoldMachine.listEncoding (pairEncoding (D := D))) (Finset.univ : Finset (D×D)).toList
  simpa only [hasMissing,Function.comp_def] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hpairs
    (idComputableInPolyTime (contextEncoding (D := D))))
    (ContextBooleanScanMachine.anyComputableInPolyTime (pairEncoding (D := D)) (contextEncoding (D := D))
      missing missingComputableInPolyTime)

noncomputable def entry (data : ℕ×ScopedInstanceMachine.Data (D := D)) : Bool×ℕ :=
  (hasMissing data,data.1)

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (contextEncoding (D := D)) selectedEncoding entry :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator hasMissingComputableInPolyTime
    (productFirstTotalComputableInPolyTime finEncodingNatBool (ScopedInstanceMachine.encoding (D := D)))

noncomputable def entries (raw : ScopedInstanceMachine.Data (D := D)) : List (Bool×ℕ) :=
  (PruneUnusedVariableMachine.activeNames raw).map (fun x => entry (x,raw))

noncomputable def entriesComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (FoldMachine.listEncoding selectedEncoding) entries :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    PruneUnusedVariableMachine.activeNamesComputableInPolyTime (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool selectedEncoding (ScopedInstanceMachine.encoding (D := D))
      entry entryComputableInPolyTime)

noncomputable def select (raw : ScopedInstanceMachine.Data (D := D)) : Bool×ℕ :=
  let chosen := FindFirstMachine.select Prod.fst (false,0) (entries raw)
  (chosen.1,chosen.2.2)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) selectedEncoding select := by
  have hf := productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool
  have hs := MachineComposition.comp (entriesComputableInPolyTime (D := D))
    (FindFirstMachine.computableInPolyTime selectedEncoding (false,0) Prod.fst hf)
  have hflag := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool selectedEncoding)
  have hpayload := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool selectedEncoding)
  have hname := MachineComposition.comp hpayload (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hflag hname

theorem hasMissing_spec (data : ℕ×ScopedInstanceMachine.Data (D := D)) :
    hasMissing data=true ↔ ∃a∈domainAt data,∃b∈domainAt data,
      b∉DomainTableMachine.lookup (data.1,LinkedComponentMachine.component (data.2,(data.1,a))) := by
  simp only [hasMissing,List.any_eq_true,Finset.mem_toList,Finset.mem_univ,true_and,
    missing,Bool.and_eq_true,decide_eq_true_eq,Prod.exists]
  exact ⟨fun ⟨a,b,ha,hb,hm⟩ => ⟨a,ha,b,hb,hm⟩,fun ⟨a,ha,b,hb,hm⟩ => ⟨a,b,ha,hb,hm⟩⟩

end ImpDichotomy.Complexity.NonlinkedRootMachine
