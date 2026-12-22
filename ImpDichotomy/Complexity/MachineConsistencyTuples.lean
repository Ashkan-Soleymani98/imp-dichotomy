import ImpDichotomy.Complexity.MachineDomainTables
import ImpDichotomy.Complexity.MachineScopePins
import ImpDichotomy.Complexity.MachinePinConsistency

/-! # Actual admissibility tests for scoped finite relation tuples

Arity is checked literally. Binary scope indices select current domain
letters by the checked dynamic lookup. Repeated scope positions and extra
requested values are checked by the genuine pin-consistency program.
-/

namespace ImpDichotomy.Complexity.ConsistencyTupleMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Context := List ℕ × (List (Finset D) × List (ℕ × D))
abbrev valuesEncoding := LabeledPolynomialMachine.valuesEncoding (D := D)
abbrev scopeEncoding := FiniteSupportMachine.encoding
def contextEncoding := ProductMachine.encoding scopeEncoding
  (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D)))
def entryEncoding := ProductMachine.encoding (singletonEncoding D)
  (ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D)))
def encoding := ProductMachine.encoding (valuesEncoding (D := D)) (contextEncoding (D := D))

def domainEntry (pair : D × (ℕ × Context (D := D))) : Bool :=
  decide (pair.1∈DomainTableMachine.lookup (pair.2.2.1[pair.2.1]?.getD 0,pair.2.2.2.1))

noncomputable def domainEntryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D)) finEncodingBoolBool domainEntry := by
  let et := ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D))
  have ha := productFirstTotalComputableInPolyTime (singletonEncoding D) et
  have ht := productSecondTotalComputableInPolyTime (singletonEncoding D) et
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D)))
  let ep := ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime scopeEncoding ep)
  have hp := MachineComposition.comp hc (productSecondTotalComputableInPolyTime scopeEncoding ep)
  have hd := MachineComposition.comp hp (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D))
    (NumberedPinMachine.pinsEncoding (D := D)))
  have hl := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hi)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  have hx := MachineComposition.comp hl (optionGetDComputableInPolyTime finEncodingNatBool 0)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd)) DomainTableMachine.memberComputableInPolyTime

def domainsCheck (pair : List D × Context (D := D)) : Bool :=
  (IndexedContextMapMachine.mapFrom domainEntry pair.2 0 pair.1).all id

noncomputable def domainsComputableInPolyTime : TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool domainsCheck := by
  have hm := IndexedContextMapMachine.computableInPolyTime (singletonEncoding D) finEncodingBoolBool
    (contextEncoding (D := D)) domainEntry domainEntryComputableInPolyTime
  exact MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

def pins (pair : List D × Context (D := D)) : List (ℕ × D) :=
  ScopePinMachine.pins (pair.2.1,pair.1)++pair.2.2.2

noncomputable def pinsComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D)) pins := by
  have hv := productFirstTotalComputableInPolyTime (valuesEncoding (D := D)) (contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime (valuesEncoding (D := D)) (contextEncoding (D := D))
  let ep := ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime scopeEncoding ep)
  have hp := MachineComposition.comp hc (productSecondTotalComputableInPolyTime scopeEncoding ep)
  have he := MachineComposition.comp hp (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D))
    (NumberedPinMachine.pinsEncoding (D := D)))
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hv)
    (ScopePinMachine.computableInPolyTime (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht he)
    (FoldMachine.appendComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))

def check (pair : List D × Context (D := D)) : Bool :=
  decide (pair.1.length=pair.2.1.length) && domainsCheck pair && PinConsistencyMachine.check (pins pair)

noncomputable def computableInPolyTime : TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool check := by
  have hv := productFirstTotalComputableInPolyTime (valuesEncoding (D := D)) (contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime (valuesEncoding (D := D)) (contextEncoding (D := D))
  let ep := ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (NumberedPinMachine.pinsEncoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime scopeEncoding ep)
  have hn := MachineComposition.comp hv (ListLengthMachine.computableInPolyTime (singletonEncoding D))
  have hm := MachineComposition.comp hs (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hm) natEqualityComputableInPolyTime
  have hand := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator heq domainsComputableInPolyTime)
    BooleanListMachine.andComputableInPolyTime
  have hp := MachineComposition.comp pinsComputableInPolyTime (PinConsistencyMachine.computableInPolyTime (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hand hp) BooleanListMachine.andComputableInPolyTime

omit [Fintype D] in
theorem domainsCheck_ofFn {n r : ℕ} (scope : Fin r → Fin n) (values : Fin r → D) (domains : CSP.Domains (Fin n) D)
    (extra : List (ℕ × D)) :
    domainsCheck (List.ofFn values,(List.ofFn (fun i => (scope i).val),(List.ofFn domains,extra)))=true ↔
      ∀i,values i∈domains (scope i) := by
  rw [domainsCheck,RationalRowMachine.mapFrom_ofFn]
  simp only [List.all_eq_true,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,id_eq]
  constructor
  · intro h i
    have hi := h i
    simpa only [domainEntry,Nat.zero_add,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,
      DomainTableMachine.lookup_ofFn,decide_eq_true_eq] using hi
  · intro h i
    simpa only [domainEntry,Nat.zero_add,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,
      DomainTableMachine.lookup_ofFn,decide_eq_true_eq] using h i

omit [Fintype D] [DecidableEq D] in
theorem scopePins_ofFn {n r : ℕ} (scope : Fin r → Fin n) (values : Fin r → D) :
    ScopePinMachine.pins (List.ofFn (fun i => (scope i).val),List.ofFn values)=
      List.ofFn (fun i => ((scope i).val,values i)) := by
  rw [ScopePinMachine.pins,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [ScopePinMachine.entry,Nat.zero_add,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

end ImpDichotomy.Complexity.ConsistencyTupleMachine
