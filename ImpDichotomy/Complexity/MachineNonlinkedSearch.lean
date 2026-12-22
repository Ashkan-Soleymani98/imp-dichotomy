import ImpDichotomy.Complexity.NonlinkedRootCorrectness
import ImpDichotomy.Complexity.MachineScopedFeasibility

/-! # Actual finite root-seed search using the compiled recursive CSP program -/

namespace ImpDichotomy.Complexity.NonlinkedSearchMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev PinsInput := ScopedInstanceMachine.Data (D := D)×List (Finset D)
def encoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D))
def contextEncoding := ProductMachine.encoding finEncodingNatBool (encoding (D := D))
def entryEncoding := ProductMachine.encoding (singletonEncoding D) (contextEncoding (D := D))

noncomputable def entry (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (data : D×(ℕ×PinsInput (D := D))) : Bool :=
  if data.1∈NonlinkedRootMachine.domainAt (data.2.1,data.2.2.1) then
    solve (LinkedComponentMachine.pinnedQuery ((data.2.2.1,(data.2.1,data.1)),data.2.2.2)) else false

noncomputable def entryComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (entryEncoding (D := D)) finEncodingBoolBool (entry solve) := by
  let ec := contextEncoding (D := D)
  have ha := productFirstTotalComputableInPolyTime (singletonEncoding D) ec
  have hctx := productSecondTotalComputableInPolyTime (singletonEncoding D) ec
  have hx := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime finEncodingNatBool (encoding (D := D)))
  have hp := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime finEncodingNatBool (encoding (D := D)))
  have hr := MachineComposition.comp hp (productFirstTotalComputableInPolyTime
    (ScopedInstanceMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hpins := MachineComposition.comp hp (productSecondTotalComputableInPolyTime
    (ScopedInstanceMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D)))
  have hdom := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hr)
    (NonlinkedRootMachine.domainAtComputableInPolyTime (D := D))
  have hvalid := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hdom)
    (FinitePredicateMachine.computableInPolyTime
      (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.elementEncoding (D := D)))
      (fun pair : D×Finset D => decide (pair.1∈pair.2)))
  have hpin := fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx ha)
  have hquery := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hpin hpins)
    (LinkedComponentMachine.pinnedQueryComputableInPolyTime (D := D))
  have hy := MachineComposition.comp hquery hsolve
  have hn := constantEncodedComputableInPolyTime (entryEncoding (D := D)) finEncodingBoolBool false
  simpa only [entry,Function.comp_def,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hvalid hy hn

noncomputable def searchSeeds (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (data : ℕ×PinsInput (D := D)) : Bool :=
  (Finset.univ : Finset D).toList.any (fun a => entry solve (a,data))

noncomputable def searchSeedsComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) finEncodingBoolBool (searchSeeds solve) := by
  have hall := constantEncodedComputableInPolyTime (contextEncoding (D := D))
    (FoldMachine.listEncoding (singletonEncoding D)) (Finset.univ : Finset D).toList
  simpa only [searchSeeds,Function.comp_def] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hall (idComputableInPolyTime (contextEncoding (D := D))))
    (ContextBooleanScanMachine.anyComputableInPolyTime (singletonEncoding D) (contextEncoding (D := D))
      (entry solve) (entryComputableInPolyTime solve hsolve))

theorem searchSeeds_spec (solve : ScopedInstanceMachine.Data (D := D)→Bool) (data : ℕ×PinsInput (D := D)) :
    searchSeeds solve data=true ↔ ∃a∈NonlinkedRootMachine.domainAt (data.1,data.2.1),
      solve (LinkedComponentMachine.pinnedQuery ((data.2.1,(data.1,a)),data.2.2))=true := by
  simp only [searchSeeds,List.any_eq_true,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha⟩
    dsimp only [entry] at ha
    split_ifs at ha with hvalid
    · exact ⟨a,hvalid,ha⟩
  · rintro ⟨a,ha,hquery⟩
    exact ⟨a,by simpa only [entry,ha,if_true] using hquery⟩

def pinsNonempty (data : PinsInput (D := D)) : Bool :=
  !ScopedFeasibilityMachine.hasEmpty (data.1.1,(data.2,data.1.2.2))

noncomputable def pinsNonemptyComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool pinsNonempty := by
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hp := productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hv := MachineComposition.comp hr (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hc))
    (ScopedFeasibilityMachine.hasEmptyComputableInPolyTime (D := D))
  exact MachineComposition.comp hm booleanNotComputableInPolyTime

noncomputable def search (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (data : ℕ×PinsInput (D := D)) : Bool :=
  if pinsNonempty data.2 then searchSeeds solve data else false

noncomputable def searchComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) finEncodingBoolBool (search solve) := by
  have hp := MachineComposition.comp (productSecondTotalComputableInPolyTime finEncodingNatBool (encoding (D := D)))
    (pinsNonemptyComputableInPolyTime (D := D))
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hp
    (searchSeedsComputableInPolyTime solve hsolve)
    (constantEncodedComputableInPolyTime (contextEncoding (D := D)) finEncodingBoolBool false)

theorem search_spec (solve : ScopedInstanceMachine.Data (D := D)→Bool) (data : ℕ×PinsInput (D := D)) :
    search solve data=true ↔ pinsNonempty data.2=true ∧
      ∃a∈NonlinkedRootMachine.domainAt (data.1,data.2.1),
        solve (LinkedComponentMachine.pinnedQuery ((data.2.1,(data.1,a)),data.2.2))=true := by
  cases h : pinsNonempty data.2 <;> simp only [search,h,Bool.false_eq_true,if_false,if_true,
    false_and,true_and,searchSeeds_spec,iff_self]

noncomputable def run (solve : ScopedInstanceMachine.Data (D := D)→Bool) (data : PinsInput (D := D)) : Bool×Bool :=
  let root := NonlinkedRootMachine.select data.1
  (root.1,if root.1 then search solve (root.2,data) else false)

noncomputable def computableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D))
      (ProductMachine.encoding finEncodingBoolBool finEncodingBoolBool) (run solve) := by
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hselected := MachineComposition.comp hr (NonlinkedRootMachine.computableInPolyTime (D := D))
  have hflag := MachineComposition.comp hselected (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hx := MachineComposition.comp hselected (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx
    (idComputableInPolyTime (encoding (D := D)))) (searchComputableInPolyTime solve hsolve)
  have hn := constantEncodedComputableInPolyTime (encoding (D := D)) finEncodingBoolBool false
  have hresult := ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hflag hy hn
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hflag hresult

end ImpDichotomy.Complexity.NonlinkedSearchMachine
