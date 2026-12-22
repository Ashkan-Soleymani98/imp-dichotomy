import ImpDichotomy.Complexity.MachineAllStrictWeakenings
import ImpDichotomy.Complexity.ScopedDomainUpdateCorrectness
import ImpDichotomy.Complexity.MachineContextFilter
import ImpDichotomy.Complexity.MachineFiniteEncodedFunction

/-! # Actual unary support queries to the compiled recursive program

Every query intersects a current domain with a singleton. The finite value
alphabet is filtered by actual executions of the supplied program, then
collected into the actual finite-domain encoding. No satisfiability oracle
or variable names in finite control are used.
-/

namespace ImpDichotomy.Complexity.WeakerCoordinateSupportMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

def contextEncoding := ProductMachine.encoding finEncodingNatBool (ScopedInstanceMachine.encoding (D := D))
def entryEncoding := ProductMachine.encoding (singletonEncoding D) (contextEncoding (D := D))

def pin (data : D×(ℕ×ScopedInstanceMachine.Data (D := D))) : ScopedInstanceMachine.Data (D := D) :=
  ScopedDomainUpdateMachine.update (data.2.2,(data.2.1,
    (DomainTableMachine.lookup (data.2.1,data.2.2.2.1)).filter (fun v => v=data.1)))

noncomputable def pinComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) pin := by
  let ec := contextEncoding (D := D)
  let er := ScopedInstanceMachine.encoding (D := D)
  have hv := productFirstTotalComputableInPolyTime (singletonEncoding D) ec
  have hc := productSecondTotalComputableInPolyTime (singletonEncoding D) ec
  have hx := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool er)
  have hr := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool er)
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd)
    (DomainTableMachine.lookupComputableInPolyTime (D := D))
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hs)
    (FiniteEncodedFunctionMachine.computableInPolyTime
      (ProductMachine.encoding (singletonEncoding D) (DomainTableMachine.elementEncoding (D := D)))
      (DomainTableMachine.elementEncoding (D := D)) (∅ : Finset D) ∅
      (fun pair : D×Finset D => pair.2.filter (fun v => v=pair.1)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hf))
    (ScopedDomainUpdateMachine.computableInPolyTime (D := D))

noncomputable def values (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (data : ℕ×ScopedInstanceMachine.Data (D := D)) : Finset D :=
  ((Finset.univ : Finset D).toList.filter (fun v => solve (pin (v,data)))).toFinset

noncomputable def valuesComputableInPolyTime
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (contextEncoding (D := D)) (DomainTableMachine.elementEncoding (D := D))
      (values solve) := by
  have ht := MachineComposition.comp (pinComputableInPolyTime (D := D)) hsolve
  have hall := constantEncodedComputableInPolyTime (contextEncoding (D := D))
    (FoldMachine.listEncoding (singletonEncoding D)) (Finset.univ : Finset D).toList
  have hf := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hall
    (idComputableInPolyTime (contextEncoding (D := D))))
    (ContextFilterMachine.computableInPolyTime (singletonEncoding D) (contextEncoding (D := D))
      (fun pair => solve (pin pair)) ht)
  exact MachineComposition.comp hf (DomainTableMachine.collectComputableInPolyTime (D := D))

theorem mem_values (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (data : ℕ×ScopedInstanceMachine.Data (D := D)) (v : D) :
    v∈values solve data ↔ solve (pin (v,data))=true := by
  simp only [values,List.mem_toFinset,List.mem_filter,Finset.mem_toList,Finset.mem_univ,
    true_and]

end ImpDichotomy.Complexity.WeakerCoordinateSupportMachine
