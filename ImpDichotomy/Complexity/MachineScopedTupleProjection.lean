import ImpDichotomy.Complexity.MachineScopeIntersection
import ImpDichotomy.Complexity.MachinePinLookup

/-! # Actual tuple projection through explicit variable/value pins

Every requested coordinate is looked up in the stack-held pin list. Missing
coordinates are omitted, giving a total function without a default element
of D. On a genuine sub-scope all coordinates exist and source order is exact.
-/

namespace ImpDichotomy.Complexity.ScopedTupleProjectionMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def encoding := ProductMachine.encoding (ScopedTableMachine.tupleEncoding (D := D))
  (ProductMachine.encoding FiniteSupportMachine.encoding FiniteSupportMachine.encoding)

def project (data : List D × (List ℕ × List ℕ)) : List D :=
  let pins:=ScopePinMachine.pins (data.2.1,data.1)
  (data.2.2.map (fun x => pins.lookup x)).flatMap Option.toList

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (ScopedTableMachine.tupleEncoding (D := D)) project := by
  have hv := productFirstTotalComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D))
    (ProductMachine.encoding FiniteSupportMachine.encoding FiniteSupportMachine.encoding)
  have ht := productSecondTotalComputableInPolyTime (ScopedTableMachine.tupleEncoding (D := D))
    (ProductMachine.encoding FiniteSupportMachine.encoding FiniteSupportMachine.encoding)
  have hs := MachineComposition.comp ht (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding FiniteSupportMachine.encoding)
  have ha := MachineComposition.comp ht (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding FiniteSupportMachine.encoding)
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hv)
    (ScopePinMachine.computableInPolyTime (D := D))
  have hlookup := MachineComposition.comp
    (productSwapComputableInPolyTime finEncodingNatBool (NumberedPinMachine.pinsEncoding (D := D)))
    (PinLookupMachine.computableInPolyTime (D := D))
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hp)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool (singletonEncoding (Option D))
      (NumberedPinMachine.pinsEncoding (D := D)) (fun p => p.2.lookup p.1) hlookup)
  have hf := ListFlattenMachine.flatMapComputableInPolyTime (singletonEncoding (Option D)) (singletonEncoding D) Option.toList
    (finiteInputFunctionComputableInPolyTime (FoldMachine.listEncoding (singletonEncoding D)) .separator (Option.toList : Option D → List D))
  simpa only [Function.comp_def,project,List.flatMap_def] using MachineComposition.comp hm hf

theorem pins_scoped (S : Finset (Fin n)) (a : S → D) :
    ScopePinMachine.pins (ScopedTableMachine.scopeData S,ScopedTableMachine.tupleData S a)=
      (finiteScopeEnumeration S).map (fun x => (x.val.val,a x)) := by
  let xs:=finiteScopeEnumeration S
  have hv : List.ofFn (fun i : Fin xs.length => a (xs.get i))=ScopedTableMachine.tupleData S a := by
    simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs a
  have hs : List.ofFn (fun i : Fin xs.length => (xs.get i).val.val)=ScopedTableMachine.scopeData S := by
    simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs (fun x => x.val.val)
  rw [←hs,←hv,ConsistencyTupleMachine.scopePins_ofFn]
  simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map xs (fun x => (x.val.val,a x))

theorem pins_scoped_consistent (S : Finset (Fin n)) (a : S → D) :
    Reduction.PinListConsistent (ScopePinMachine.pins (ScopedTableMachine.scopeData S,ScopedTableMachine.tupleData S a)) := by
  rw [pins_scoped]
  intro x b e hb he
  obtain ⟨u,_,hu⟩:=List.mem_map.mp hb
  obtain ⟨v,_,hv⟩:=List.mem_map.mp he
  have hvar : u=v := Subtype.ext (Fin.ext ((congrArg Prod.fst hu).trans (congrArg Prod.fst hv).symm))
  exact (congrArg Prod.snd hu).symm.trans ((congrArg a hvar).trans (congrArg Prod.snd hv))

theorem lookup_scoped (S : Finset (Fin n)) (a : S → D) (x : S) :
    (ScopePinMachine.pins (ScopedTableMachine.scopeData S,ScopedTableMachine.tupleData S a)).lookup x.val.val=some (a x) := by
  apply Reduction.pinMapOfList_eq_some_of_mem _ (pins_scoped_consistent S a)
  rw [pins_scoped]
  exact List.mem_map.mpr ⟨x,finiteScopeEnumeration_complete S x,rfl⟩

theorem project_canonical (S T : Finset (Fin n)) (hTS : T⊆S) (a : S → D) :
    project (ScopedTableMachine.tupleData S a,(ScopedTableMachine.scopeData S,ScopedTableMachine.scopeData T))=
      ScopedTableMachine.tupleData T (fun x => a ⟨x.val,hTS x.property⟩) := by
  have hmap : (ScopedTableMachine.scopeData T).map
      (fun x => (ScopePinMachine.pins (ScopedTableMachine.scopeData S,ScopedTableMachine.tupleData S a)).lookup x)=
        (ScopedTableMachine.tupleData T (fun x => a ⟨x.val,hTS x.property⟩)).map some := by
    unfold ScopedTableMachine.scopeData ScopedTableMachine.tupleData
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro x _
    exact lookup_scoped S a ⟨x.val,hTS x.property⟩
  rw [project,hmap]
  simp only [List.flatMap_map,Option.toList_some,List.flatMap_singleton']

end ImpDichotomy.Complexity.ScopedTupleProjectionMachine
