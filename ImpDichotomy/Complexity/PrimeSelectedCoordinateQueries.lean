import ImpDichotomy.Complexity.OrderedSelectedCoordinatePins

/-! # Exact fixed-prime named-coordinate inputs for the partial-pin backend -/

namespace ImpDichotomy.Complexity.SelectedCoordinatePins

open Algebra CSP CSP.ScopedInstance CSP.HeterogeneousAffine
open LinearEquationDictionary LinearSolutionImage PartialCoordinatePinMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)

abbrev PrimeCoordinate (p : ℕ) :=
  {z : Coordinate (variableWitness w hm P hclosed hne) //
    (variableWitness w hm P hclosed hne z.1).prime z.2 = p}

noncomputable def fieldRows (p : ℕ) (coordinates : List (PrimeCoordinate w hm P hclosed hne p))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) :
    List (PrimeCoordinatePinMachine.FieldPin p) :=
  coordinates.map (fun z => ((z.val.1.val.val,z.val.2.val),
    PrimeAffine.primeCastHom z.property (selectedValues w hm P hclosed hne t z.val.1 z.val.2)))

theorem fieldRows_pins (p : ℕ) [Fact p.Prime]
    (coordinates : List (PrimeCoordinate w hm P hclosed hne p))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) :
    PrimeCoordinatePinMachine.pins p (fieldRows w hm P hclosed hne p coordinates t) =
      orderedPins w hm P hclosed hne (coordinates.map Subtype.val) t := by
  rw [PrimeCoordinatePinMachine.pins,fieldRows,orderedPins,List.map_map,List.map_map]
  apply List.map_congr_left
  intro z _
  have hval {q p : ℕ} (h : q = p) (a : ZMod q) : (PrimeAffine.primeCastHom h a).val = a.val := by
    subst p
    rfl
  simp only [Function.comp_def,PrimeCoordinatePinMachine.pin,localPin,hval,z.property]

theorem fieldRows_query_correct (p : ℕ) [Fact p.Prime]
    (hcard : P.BoundedArity R)
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hw : IsIdempotent w) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (coordinates : List (PrimeCoordinate w hm P hclosed hne p))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    NonlinkedPartialCoordinateMachine.primeQuery p w hm solve
      (fieldRows w hm P hclosed hne p coordinates t,raw) = true ↔
      ∃ (φ : P.vars → D) (hφ : φ ∈ P.Solutions),
        ∀ j ∈ coordinateSet w hm P hclosed hne (coordinates.map Subtype.val),
          flatten (variableWitness w hm P hclosed hne)
            (fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩) j = t j := by
  rw [NonlinkedPartialCoordinateMachine.primeQuery,fieldRows_pins]
  exact ordered_query_correct w hm P hclosed hne hcard htables hw hcycle hnf hnl
    raw hraw _ t solve hIH

end ImpDichotomy.Complexity.SelectedCoordinatePins
