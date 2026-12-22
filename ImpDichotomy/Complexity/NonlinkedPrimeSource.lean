import ImpDichotomy.Complexity.ArbitraryPrimeCoordinateQueries
import ImpDichotomy.Complexity.MachineActiveLinearCoordinateNames

/-!
# The actual original-solution image on named prime coordinates

The source relation lives on all binary name pairs. Its genuine local
quotient coordinates are extended by zero outside the actual names. The
relation is the image of original CSP solutions, rather than of quotient
constraint solutions.
-/

namespace ImpDichotomy.Complexity.NonlinkedPrimeSource

open Algebra CSP LinearEquationDictionary LinearKernelWitnessCatalogue LinearSolutionImage
open ActiveLinearCoordinateMachine ActiveLinearCoordinateNameMachine
open scoped BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {m n : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (p : ℕ)

noncomputable def slotValue (a : Classes w P) (slot : PrimeSlot w hm P hclosed hne p) : ZMod p :=
  PrimeAffine.primeCastHom slot.property
    ((variableWitness w hm P hclosed hne slot.val.1).equiv (a slot.val.1) slot.val.2)

noncomputable def namedCoordinates (a : Classes w P) : PrimeCoordinatePinMachine.Name → ZMod p :=
  Function.extend (slotName w hm P hclosed hne p) (slotValue w hm P hclosed hne p a) (fun _ => 0)

theorem namedCoordinates_at_slot (a : Classes w P) (slot : PrimeSlot w hm P hclosed hne p) :
    namedCoordinates w hm P hclosed hne p a (slotName w hm P hclosed hne p slot) =
      slotValue w hm P hclosed hne p a slot :=
  (slotName_injective w hm P hclosed hne p).extend_apply _ _ slot

theorem namedCoordinates_outside (a : Classes w P) (name : PrimeCoordinatePinMachine.Name)
    (hname : ¬∃ slot : PrimeSlot w hm P hclosed hne p,slotName w hm P hclosed hne p slot = name) :
    namedCoordinates w hm P hclosed hne p a name = 0 :=
  Function.extend_apply' _ _ _ hname

noncomputable def namedCoordinatesHom : OperationHom (classOperation w P hclosed hne)
    (sumOperation (G := PrimeCoordinatePinMachine.Name → ZMod p) (k := m)) where
  toFun := namedCoordinates w hm P hclosed hne p
  map_operation args := by
    classical
    funext name
    simp only [sumOperation,Finset.sum_apply]
    by_cases hn : ∃ slot : PrimeSlot w hm P hclosed hne p,slotName w hm P hclosed hne p slot = name
    · obtain ⟨slot,rfl⟩ := hn
      change namedCoordinates w hm P hclosed hne p (classOperation w P hclosed hne args)
          (slotName w hm P hclosed hne p slot) =
        ∑ i : Fin m,namedCoordinates w hm P hclosed hne p (args i) (slotName w hm P hclosed hne p slot)
      simp only [namedCoordinates_at_slot,slotValue,classOperation]
      rw [(variableWitness w hm P hclosed hne slot.val.1).map_operation]
      simp only [map_sum]
    · change namedCoordinates w hm P hclosed hne p (classOperation w P hclosed hne args) name =
        ∑ i : Fin m,namedCoordinates w hm P hclosed hne p (args i) name
      simp only [namedCoordinates_outside w hm P hclosed hne p _ name hn,Finset.sum_const_zero]

noncomputable def source : Set (PrimeCoordinatePinMachine.Name → ZMod p) :=
  namedCoordinates w hm P hclosed hne p '' realizedClasses w P

theorem source_closed
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D))) :
    IsSubuniverse (sumOperation (G := PrimeCoordinatePinMachine.Name → ZMod p) (k := m))
      (source w hm P hclosed hne p) :=
  (namedCoordinatesHom w hm P hclosed hne p).image_isSubuniverse
    (realizedClasses_closed w P hclosed hne htables)

theorem mem_source_iff (v : PrimeCoordinatePinMachine.Name → ZMod p) :
    v ∈ source w hm P hclosed hne p ↔ ∃ (φ : P.vars → D) (hφ : φ ∈ P.Solutions),
      namedCoordinates w hm P hclosed hne p (fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩) = v := by
  constructor
  · rintro ⟨a,⟨φ,hφ,hcodes⟩,he⟩
    refine ⟨φ,hφ,?_⟩
    have ha : (fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩) = a :=
      funext (fun x => Subtype.ext (hcodes x))
    rw [ha]
    exact he
  · rintro ⟨φ,hφ,he⟩
    exact ⟨_,⟨φ,hφ,fun _ => rfl⟩,he⟩

theorem source_nonempty_iff : (source w hm P hclosed hne p).Nonempty ↔ P.Solutions.Nonempty := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨φ,hφ,_⟩ := (mem_source_iff w hm P hclosed hne p v).mp hv
    exact ⟨φ,hφ⟩
  · rintro ⟨φ,hφ⟩
    exact ⟨_,(mem_source_iff w hm P hclosed hne p _).mpr ⟨φ,hφ,rfl⟩⟩

theorem namedCoordinates_zero_off_source_names (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (a : Classes w P)
    (name : PrimeCoordinatePinMachine.Name) (hname : name ∉ names w hm p raw) :
    namedCoordinates w hm P hclosed hne p a name = 0 := by
  apply namedCoordinates_outside
  rintro ⟨slot,rfl⟩
  exact hname (slotName_mem w hm P hclosed hne p raw hraw slot)

end ImpDichotomy.Complexity.NonlinkedPrimeSource
