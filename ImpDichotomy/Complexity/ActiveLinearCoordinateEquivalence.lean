import ImpDichotomy.Complexity.ActiveLinearCoordinateTerms

/-!
# Active matrix columns are exactly the actual quotient witness coordinates

The equivalence records every coordinate and its originating variable. In
particular no inactive padded coordinate remains in a prime block.
-/

namespace ImpDichotomy.Complexity.ActiveLinearCoordinateMachine

open Algorithm Algebra LinearKernelWitnessCatalogue LinearEquationDictionary CSP.HeterogeneousAffine

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}

abbrev Slot (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) :=
  (x : P.vars) × Fin (variableWitness w hm P hclosed hne x).dimension

abbrev PrimeSlot (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ) :=
  {slot : Slot w hm P hclosed hne // (variableWitness w hm P hclosed hne slot.1).prime slot.2=p}

noncomputable def number (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ)
    (slot : PrimeSlot w hm P hclosed hne p) : ℕ := slot.val.1.val.val*blockWidth w hm+slot.val.2.val

theorem number_injective (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ) :
    Function.Injective (number w hm P hclosed hne p) := by
  intro a b hab
  apply Subtype.ext
  exact slotColumn_injective (variableWitness w hm P hclosed hne) (variableNumber P)
    (blockWidth w hm) (blockWidth_pos w hm)
    (fun x => dimension_le_blockWidth w hm (variableSubset w P hclosed hne x)) hab

theorem number_mem (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (slot : PrimeSlot w hm P hclosed hne p) : number w hm P hclosed hne p slot∈columns w hm p raw :=
  column_mem_represents w hm p P raw hraw slot.val.1.val slot.val.1.property
    (variableSubset w P hclosed hne slot.val.1) rfl slot.val.2 slot.property

theorem column_exists_slot (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : CSP.ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    {col : ℕ} (hcol : col∈columns w hm p raw) :
    ∃ slot : PrimeSlot w hm P hclosed hne p,number w hm P hclosed hne p slot=col := by
  obtain ⟨x,hx,hcol⟩:=List.mem_flatMap.mp hcol
  rw [hraw.1] at hx
  obtain ⟨y,_,rfl⟩:=List.mem_map.mp hx
  obtain ⟨j,hj,hnumber⟩:=List.mem_map.mp hcol
  rw [hraw.2.1,DomainTableMachine.lookup_ofFn] at hj
  change j∈localCoordinates w hm p (variableSubset w P hclosed hne y).val at hj
  rw [localCoordinates_good] at hj
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hj
  refine ⟨⟨⟨y,i⟩,of_decide_eq_true (List.mem_filter.mp hi).2⟩,hnumber⟩

noncomputable def coordinateEquivalence (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (p : ℕ) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) :
    PrimeSlot w hm P hclosed hne p ≃ Fin (columns w hm p raw).length := by
  let f : PrimeSlot w hm P hclosed hne p → {col // col∈columns w hm p raw} :=
    fun slot => ⟨number w hm P hclosed hne p slot,number_mem w hm P hclosed hne p raw hraw slot⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact number_injective w hm P hclosed hne p (congrArg Subtype.val hab)
  have hsurj : Function.Surjective f := by
    intro col
    obtain ⟨slot,hslot⟩:=column_exists_slot w hm P hclosed hne p raw hraw col.property
    exact ⟨slot,Subtype.ext hslot⟩
  exact (Equiv.ofBijective f ⟨hinj,hsurj⟩).trans
    ((columns_nodup_represents w hm p P raw hraw).getEquiv (columns w hm p raw)).symm

theorem get_coordinateEquivalence (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : CSP.ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (p : ℕ) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (slot : PrimeSlot w hm P hclosed hne p) :
    (columns w hm p raw).get (coordinateEquivalence w hm P hclosed hne p raw hraw slot)=
      number w hm P hclosed hne p slot := by
  exact congrArg Subtype.val ((columns_nodup_represents w hm p P raw hraw).getEquiv
    (columns w hm p raw) |>.apply_symm_apply
      ⟨number w hm P hclosed hne p slot,number_mem w hm P hclosed hne p raw hraw slot⟩)

end ImpDichotomy.Complexity.ActiveLinearCoordinateMachine
