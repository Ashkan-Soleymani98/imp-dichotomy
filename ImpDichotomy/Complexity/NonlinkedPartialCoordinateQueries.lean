import ImpDichotomy.Complexity.SelectedCoordinatePins
import ImpDichotomy.Complexity.MachinePrimeCoordinatePins
import ImpDichotomy.Complexity.NonlinkedSearchCorrectness

/-!
# Actual selected-coordinate queries using strictly smaller CSP calls

The value graph and root selector consult the original instance. Only the
pin-domain array is passed separately to the nonlinked search, so no cycle
consistency of the pinned instance is assumed.
-/

namespace ImpDichotomy.Complexity.NonlinkedPartialCoordinateMachine

open Turing Computability MachineComposition Algebra CSP
open PartialCoordinatePinMachine SelectedCoordinatePins LinearEquationDictionary LinearSolutionImage
open CSP.HeterogeneousAffine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

def encoding := ProductMachine.encoding PartialCoordinatePinMachine.pinsEncoding
  (ScopedInstanceMachine.encoding (D := D))

noncomputable def query (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (data : List Pin × ScopedInstanceMachine.Data (D := D)) : Bool :=
  (NonlinkedSearchMachine.run solve
    (data.2,(pinInstance w hm (data.2,data.1)).2.1)).2

noncomputable def computableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding (D := D)) finEncodingBoolBool (query w hm solve) := by
  let er := ScopedInstanceMachine.encoding (D := D)
  let ed := DomainTableMachine.encoding (D := D)
  let ec := PartitionEdgeMachine.constraintsEncoding (D := D)
  have hp := productFirstTotalComputableInPolyTime PartialCoordinatePinMachine.pinsEncoding er
  have hr := productSecondTotalComputableInPolyTime PartialCoordinatePinMachine.pinsEncoding er
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hp)
    (PartialCoordinatePinMachine.computableInPolyTime w hm)
  have ht := MachineComposition.comp hnew
    (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding (ProductMachine.encoding ed ec))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime ed ec)
  have hrun := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hd)
    (NonlinkedSearchMachine.computableInPolyTime solve hsolve)
  exact MachineComposition.comp hrun (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingBoolBool)

theorem query_correct (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hw : IsIdempotent w) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (pins : List Pin) (hpins : ∀ x ∈ P.vars,IsSubuniverse w (profile w hm P pins x : Set D))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    query w hm solve (pins,raw) = true ↔ (P.withDomains (profile w hm P pins)).Solutions.Nonempty := by
  have hnew := pinInstance_represents w hm P raw hraw pins
  simpa only [query,hnew.2.1] using
    (NonlinkedSearchMachine.run_correct_of_not_linked P hcard hclosed htables (by omega) hw hcycle hnf hnl
      raw hraw (profile w hm P pins) (fun x _ => profile_subset w hm P pins x) hpins solve hIH).2

theorem selected_satisfiable_iff (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains)
    (selected : Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) :
    (P.withDomains (profile w hm P (selectedPins w hm P hclosed hne selected t))).Solutions.Nonempty ↔
      ∃ (φ : P.vars → D) (hφ : φ ∈ P.Solutions),∀ j ∈ selected,
        flatten (variableWitness w hm P hclosed hne)
          (fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩) j = t j := by
  constructor
  · rintro ⟨φ,hφ⟩
    have hold := P.withDomains_solution _ (profile_subset w hm P _) hφ
    refine ⟨φ,hold,?_⟩
    exact (selected_profile_flatten_iff w hm P hclosed hne selected t (fun x => ⟨φ x,hold.1 x⟩)).mp hφ.1
  · rintro ⟨φ,hφ,hflat⟩
    refine ⟨φ,?_,hφ.2⟩
    exact (selected_profile_flatten_iff w hm P hclosed hne selected t (fun x => ⟨φ x,hφ.1 x⟩)).mpr hflat

theorem selected_query_correct (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (P : ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hne : P.NonemptyDomains) (hw : IsIdempotent w)
    (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (selected : Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    query w hm solve (selectedPins w hm P hclosed hne selected t,raw) = true ↔
      ∃ (φ : P.vars → D) (hφ : φ ∈ P.Solutions),∀ j ∈ selected,
        flatten (variableWitness w hm P hclosed hne)
          (fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩) j = t j := by
  exact (query_correct w hm P hcard hclosed htables hw hcycle hnf hnl raw hraw _
    (fun x _ => selected_profile_closed w hm P hclosed hne hw selected t x) solve hIH).trans
      (selected_satisfiable_iff w hm P hclosed hne selected t)

variable (p : ℕ) [Fact p.Prime]

noncomputable def primeQuery (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (data : List (PrimeCoordinatePinMachine.FieldPin p) × ScopedInstanceMachine.Data (D := D)) : Bool :=
  query w hm solve (PrimeCoordinatePinMachine.pins p data.1,data.2)

noncomputable def primeQueryComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (PrimeCoordinatePinMachine.encoding (D := D) p) finEncodingBoolBool (primeQuery p w hm solve) := by
  have hp := MachineComposition.comp
    (productFirstTotalComputableInPolyTime (PrimeCoordinatePinMachine.fieldPinsEncoding p) (ScopedInstanceMachine.encoding (D := D)))
      (PrimeCoordinatePinMachine.computableInPolyTime p)
  have hr := productSecondTotalComputableInPolyTime (PrimeCoordinatePinMachine.fieldPinsEncoding p) (ScopedInstanceMachine.encoding (D := D))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hr)
    (computableInPolyTime w hm solve hsolve)

end ImpDichotomy.Complexity.NonlinkedPartialCoordinateMachine
