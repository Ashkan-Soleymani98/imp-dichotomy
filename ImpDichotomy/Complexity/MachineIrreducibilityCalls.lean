import ImpDichotomy.Complexity.MachineIrreducibilityFiberInputs

/-! # Actual complete query-by-value recursive-call construction

Each call retains its query and pinned value together with the fully written
smaller scoped-instance input. Domain values come from the actual queried
domain subset. All list scans and fibre writers have genuine polynomial
TM2 certificates; no recursive solver is used in this construction.
-/

namespace ImpDichotomy.Complexity.IrreducibilityCallMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k m n : ℕ}

abbrev Call := IrreducibilityQueryMachine.Query (D := D) (k := k) × (D × ScopedInstanceMachine.Data (D := D))
def callEncoding := ProductMachine.encoding (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k))
  (ProductMachine.encoding (singletonEncoding D) (ScopedInstanceMachine.encoding (D := D)))
def outputEncoding := FoldMachine.listEncoding (callEncoding (D := D) (k := k))

noncomputable def emit (data : D × IrreducibilityFiberMachine.Base (D := D) (k := k)) : Call (D := D) (k := k) :=
  (data.2.1,(data.1,IrreducibilityFiberMachine.fiber (data.2,data.1)))

noncomputable def emitComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding D) (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k)))
      (callEncoding (D := D) (k := k)) emit := by
  have ha := productFirstTotalComputableInPolyTime (singletonEncoding D) (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k))
  have hb := productSecondTotalComputableInPolyTime (singletonEncoding D) (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k))
  have hq := MachineComposition.comp hb (productFirstTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D)))
  have hf := MachineComposition.comp (productSwapComputableInPolyTime (singletonEncoding D) (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k)))
    (IrreducibilityFiberMachine.computableInPolyTime (D := D) (k := k))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hq
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hf)

noncomputable def atQuery (data : IrreducibilityFiberMachine.Base (D := D) (k := k)) : List (Call (D := D) (k := k)) :=
  (DomainTableMachine.lookup (data.1.2,data.2.2.1)).toList.map (fun a => emit (a,data))

noncomputable def atQueryComputableInPolyTime :
    TM2ComputableInPolyTime (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k)) (outputEncoding (D := D) (k := k)) atQuery := by
  have hq := productFirstTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
  have hx := MachineComposition.comp hq (productSecondTotalComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) finEncodingNatBool)
  have hraw := productSecondTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
  have ht := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd) (DomainTableMachine.lookupComputableInPolyTime (D := D))
  have hvalues := MachineComposition.comp hs (finiteInputFunctionComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D)) .separator
    (fun S : Finset D => S.toList))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hvalues
    (idComputableInPolyTime (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k))))
    (encodedListMapWithContextComputableInPolyTime (singletonEncoding D) (callEncoding (D := D) (k := k))
      (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k)) emit emitComputableInPolyTime)

noncomputable def calls (domain : D ≃ Fin k) (w : (Fin m → D) → D) (raw : ScopedInstanceMachine.Data (D := D)) :
    List (Call (D := D) (k := k)) :=
  (IrreducibilityQueryMachine.queries domain w raw).flatMap (fun q => atQuery (q,raw))

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (outputEncoding (D := D) (k := k)) (calls domain w) := by
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (IrreducibilityQueryMachine.computableInPolyTime domain w) (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k))
      (outputEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D)) atQuery atQueryComputableInPolyTime)
  simpa only [Function.comp_def,calls,List.flatMap_def] using MachineComposition.comp hm
    (ListFlattenMachine.computableInPolyTime (callEncoding (D := D) (k := k)))

theorem queryList_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    IrreducibilityQueryMachine.queries domain w (ScopedInstanceMachine.canonical P)=
      (CSP.irreducibilityQueries domain w P hP).map (IrreducibilityQueryMachine.eraseQuery domain w P hP) :=
  IrreducibilityQueryMachine.queries_canonical domain w P hP

theorem atQuery_mem (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (q : CSP.IrreducibilityQuery domain w P hP) (call : Call (D := D) (k := k)) :
    call∈atQuery (IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P) ↔
      ∃a∈P.domains q.variable.val,call=(IrreducibilityQueryMachine.eraseQuery domain w P hP q,
        (a,IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))) := by
  simp only [atQuery,ScopedInstanceMachine.canonical,IrreducibilityQueryMachine.eraseQuery,DomainTableMachine.lookup_ofFn,
    List.mem_map,Finset.mem_toList,emit,CSP.IrreducibilityQuery.variable]
  exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

theorem calls_descriptors_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    (calls domain w (ScopedInstanceMachine.canonical P)).map (fun call => (call.1,call.2.1))=
      (CSP.irreducibilityQueries domain w P hP).flatMap (fun q =>
        (P.domains q.variable.val).toList.map (fun a => (IrreducibilityQueryMachine.eraseQuery domain w P hP q,a))) := by
  rw [calls,queryList_canonical domain w P hP]
  simp only [List.map_flatMap,List.flatMap_map,atQuery,List.map_map,Function.comp_def,ScopedInstanceMachine.canonical,
    IrreducibilityQueryMachine.eraseQuery,DomainTableMachine.lookup_ofFn,emit,CSP.IrreducibilityQuery.variable]

theorem calls_length_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    (calls domain w (ScopedInstanceMachine.canonical P)).length=CSP.irreducibilityRecursiveQueryBudget domain w P hP := by
  rw [calls,queryList_canonical domain w P hP,List.length_flatMap]
  simp only [List.map_map,Function.comp_def,atQuery,List.length_map,Finset.length_toList,ScopedInstanceMachine.canonical,
    IrreducibilityQueryMachine.eraseQuery,DomainTableMachine.lookup_ofFn,CSP.irreducibilityRecursiveQueryBudget,CSP.IrreducibilityQuery.variable]

theorem calls_length_le (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    (calls domain w (ScopedInstanceMachine.canonical P)).length≤n^2*2^(k*k)*k := by
  rw [calls_length_canonical]
  exact CSP.irreducibilityRecursiveQueryBudget_le domain w P hP

theorem call_mem_represents (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (call : Call (D := D) (k := k)) (hcall : call∈calls domain w (ScopedInstanceMachine.canonical P)) :
    ∃q : CSP.IrreducibilityQuery domain w P hP,∃a : D,∃ha : a∈P.domains q.variable.val,
      call.1=IrreducibilityQueryMachine.eraseQuery domain w P hP q ∧ call.2.1=a ∧
      ScopedInstanceMachine.Represents (q.fiberInstance a ha) call.2.2 ∧ (q.fiberInstance a ha).maxDomainSize<P.maxDomainSize := by
  rw [calls,queryList_canonical domain w P hP] at hcall
  obtain ⟨rawq,hrawq,hcall⟩:=List.mem_flatMap.mp hcall
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hrawq
  obtain ⟨a,ha,rfl⟩:=(atQuery_mem domain w P hP q call).mp hcall
  exact ⟨q,a,ha,rfl,rfl,IrreducibilityFiberMachine.fiber_represents domain w P hP q a ha,q.fiber_maxDomainSize_lt a ha⟩

end ImpDichotomy.Complexity.IrreducibilityCallMachine
