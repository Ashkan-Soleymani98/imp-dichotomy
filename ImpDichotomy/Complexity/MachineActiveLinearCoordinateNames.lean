import ImpDichotomy.Complexity.ActiveLinearCoordinateEquivalence
import ImpDichotomy.Complexity.MachinePrimeCoordinatePins

/-! # Actual original-name enumeration of all quotient coordinates of a prime

The fixed subset dictionary supplies local coordinates. Original binary
variable names remain on stacks and are paired with the local indices.
Flattening the pairs gives exactly the existing actual matrix columns.
-/

namespace ImpDichotomy.Complexity.ActiveLinearCoordinateNameMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

abbrev Name := PrimeCoordinatePinMachine.Name
abbrev nameEncoding := PrimeCoordinatePinMachine.nameEncoding
abbrev encoding := FoldMachine.listEncoding nameEncoding

def pairEntry (data : ℕ×ℕ) : Name := (data.2,data.1)

noncomputable def pairEntryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool) nameEncoding pairEntry :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
    (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)

noncomputable def entry (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ)
    (data : ℕ×List (Finset D)) : List Name :=
  (ActiveLinearCoordinateMachine.localCoordinates w hm p (DomainTableMachine.lookup data)).map (fun j=>(data.1,j))

noncomputable def entryComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))
      encoding (entry w hm p) := by
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.encoding (D := D))
  have hj := MachineComposition.comp DomainTableMachine.lookupComputableInPolyTime
    (ActiveLinearCoordinateMachine.localCoordinatesComputableInPolyTime w hm p)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hj hx)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool nameEncoding finEncodingNatBool
      pairEntry pairEntryComputableInPolyTime)

noncomputable def names (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : List Name :=
  raw.1.flatMap (fun x=>entry w hm p (x,raw.2.1))

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) encoding (names w hm p) := by
  let ed := DomainTableMachine.encoding (D := D)
  let ec := PartitionEdgeMachine.constraintsEncoding (D := D)
  have hv := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ProductMachine.encoding ed ec)
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (ProductMachine.encoding ed ec)
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime ed ec)
  have hmap := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hd)
    (encodedListMapWithContextComputableInPolyTime finEncodingNatBool encoding ed
      (entry w hm p) (entryComputableInPolyTime w hm p))
  simpa only [names,Function.comp_def,List.flatMap_def] using MachineComposition.comp hmap
    (ListFlattenMachine.computableInPolyTime nameEncoding)

theorem map_number (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) (raw : ScopedInstanceMachine.Data (D := D)) :
    (names w hm p raw).map (fun z=>z.1*blockWidth w hm+z.2)=ActiveLinearCoordinateMachine.columns w hm p raw := by
  simp only [names,ActiveLinearCoordinateMachine.columns,List.map_flatMap]
  apply List.flatMap_congr
  intro x _
  simp only [entry,ActiveLinearCoordinateMachine.entry,IndexShiftMachine.indices,List.map_map,Function.comp_def]

theorem names_nodup (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) : (names w hm p raw).Nodup := by
  have h := ActiveLinearCoordinateMachine.columns_nodup_represents w hm p P raw hraw
  rw [←map_number] at h
  exact h.of_map _

noncomputable def slotName (w : (Fin m→D)→D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ)
    (slot : ActiveLinearCoordinateMachine.PrimeSlot w hm P hclosed hne p) : Name :=
  (slot.val.1.val.val,slot.val.2.val)

theorem slotName_mem (w : (Fin m→D)→D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (slot : ActiveLinearCoordinateMachine.PrimeSlot w hm P hclosed hne p) :
    slotName w hm P hclosed hne p slot∈names w hm p raw := by
  apply List.mem_flatMap.mpr
  refine ⟨slot.val.1.val.val,?_,?_⟩
  · rw [hraw.1]
    exact (PartitionAssignedVariablesMachine.mem_scopeData P.vars slot.val.1.val.val).mpr
      ⟨slot.val.1.val,slot.val.1.property,rfl⟩
  · rw [entry,hraw.2.1,DomainTableMachine.lookup_ofFn]
    apply List.mem_map.mpr
    exact ⟨slot.val.2.val,ActiveLinearCoordinateMachine.localCoordinates_mem w hm p
      (variableSubset w P hclosed hne slot.val.1) slot.val.2 slot.property,rfl⟩

theorem exists_slot (w : (Fin m→D)→D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    {name : Name} (hname : name∈names w hm p raw) :
    ∃slot : ActiveLinearCoordinateMachine.PrimeSlot w hm P hclosed hne p,
      slotName w hm P hclosed hne p slot=name := by
  obtain ⟨x,hx,hn⟩ := List.mem_flatMap.mp hname
  rw [hraw.1] at hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
  rw [hraw.2.1,DomainTableMachine.lookup_ofFn] at hj
  change j∈ActiveLinearCoordinateMachine.localCoordinates w hm p (variableSubset w P hclosed hne y).val at hj
  rw [ActiveLinearCoordinateMachine.localCoordinates_good] at hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact ⟨⟨⟨y,i⟩,of_decide_eq_true (List.mem_filter.mp hi).2⟩,rfl⟩

theorem slotName_injective (w : (Fin m→D)→D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ) :
    Function.Injective (slotName w hm P hclosed hne p) := by
  intro a b hab
  apply ActiveLinearCoordinateMachine.number_injective w hm P hclosed hne p
  exact congrArg (fun z : Name=>z.1*blockWidth w hm+z.2) hab

noncomputable def coordinateEquivalence (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (p : ℕ) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) :
    ActiveLinearCoordinateMachine.PrimeSlot w hm P hclosed hne p ≃ Fin (names w hm p raw).length := by
  let f : ActiveLinearCoordinateMachine.PrimeSlot w hm P hclosed hne p → {name // name∈names w hm p raw} :=
    fun slot=>⟨slotName w hm P hclosed hne p slot,slotName_mem w hm P hclosed hne p raw hraw slot⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact slotName_injective w hm P hclosed hne p (congrArg Subtype.val hab)
  have hsurj : Function.Surjective f := by
    intro name
    obtain ⟨slot,hslot⟩ := exists_slot w hm P hclosed hne p raw hraw name.property
    exact ⟨slot,Subtype.ext hslot⟩
  exact (Equiv.ofBijective f ⟨hinj,hsurj⟩).trans
    ((names_nodup w hm p P raw hraw).getEquiv (names w hm p raw)).symm

theorem get_coordinateEquivalence (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (p : ℕ) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)
    (slot : ActiveLinearCoordinateMachine.PrimeSlot w hm P hclosed hne p) :
    (names w hm p raw).get (coordinateEquivalence w hm P hclosed hne p raw hraw slot)=
      slotName w hm P hclosed hne p slot := by
  exact congrArg Subtype.val ((names_nodup w hm p P raw hraw).getEquiv (names w hm p raw)
    |>.apply_symm_apply
      ⟨slotName w hm P hclosed hne p slot,slotName_mem w hm P hclosed hne p raw hraw slot⟩)

end ImpDichotomy.Complexity.ActiveLinearCoordinateNameMachine
