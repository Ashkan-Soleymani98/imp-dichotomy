import ImpDichotomy.Complexity.NonlinkedPartialCoordinateQueries

/-!
# Ordered coordinate-name lists for the actual partial-pin backend

An arbitrary finite list of genuine local coordinates determines the
selected set. The list may be reordered or contain duplicates. Thus a
prefix learner can use its own maintained coordinate order while calling
the same actual binary pin program.
-/

namespace ImpDichotomy.Complexity.SelectedCoordinatePins

open Algebra CSP CSP.ScopedInstance CSP.HeterogeneousAffine
open LinearKernelWitnessCatalogue LinearEquationDictionary LinearSolutionImage
open PartialCoordinatePinDictionary PartialCoordinatePinMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)

noncomputable def coordinateSet (coordinates : List (Coordinate (variableWitness w hm P hclosed hne))) :
    Finset (Fin (Fintype.card (Coordinate (variableWitness w hm P hclosed hne)))) := by
  classical
  exact coordinates.toFinset.image (coordinateEquiv (variableWitness w hm P hclosed hne))

noncomputable def orderedPins (coordinates : List (Coordinate (variableWitness w hm P hclosed hne)))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) : List Pin :=
  coordinates.map (fun z => localPin w hm P hclosed hne z.1 z.2
    (selectedValues w hm P hclosed hne t z.1 z.2))

theorem mem_coordinateSet (coordinates : List (Coordinate (variableWitness w hm P hclosed hne)))
    (z : Coordinate (variableWitness w hm P hclosed hne)) :
    coordinateEquiv (variableWitness w hm P hclosed hne) z ∈ coordinateSet w hm P hclosed hne coordinates ↔
      z ∈ coordinates := by
  classical
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    have hyz := (coordinateEquiv (variableWitness w hm P hclosed hne)).injective he
    exact hyz ▸ List.mem_toFinset.mp hy
  · intro h
    exact Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr h,rfl⟩

theorem orderedPins_mem_iff (coordinates : List (Coordinate (variableWitness w hm P hclosed hne)))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) (pin : Pin) :
    pin ∈ orderedPins w hm P hclosed hne coordinates t ↔
      pin ∈ selectedPins w hm P hclosed hne (coordinateSet w hm P hclosed hne coordinates) t := by
  classical
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    apply localPin_mem w hm P hclosed hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_coordinateSet w hm P hclosed hne coordinates ⟨z.1,z.2⟩).mpr (by simpa only [Sigma.eta] using hz)⟩
  · intro h
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have hglobal := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    have hcoord := (mem_coordinateSet w hm P hclosed hne coordinates ⟨x,j⟩).mp hglobal
    exact List.mem_map.mpr ⟨⟨x,j⟩,hcoord,rfl⟩

theorem ordered_profile_eq (coordinates : List (Coordinate (variableWitness w hm P hclosed hne)))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) :
    profile w hm P (orderedPins w hm P hclosed hne coordinates t) =
      profile w hm P (selectedPins w hm P hclosed hne (coordinateSet w hm P hclosed hne coordinates) t) :=
  profile_eq_of_mem_iff w hm P _ _ (orderedPins_mem_iff w hm P hclosed hne coordinates t)

theorem ordered_profile_closed (hw : IsIdempotent w)
    (coordinates : List (Coordinate (variableWitness w hm P hclosed hne)))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j)) (x : Fin n) :
    IsSubuniverse w (profile w hm P (orderedPins w hm P hclosed hne coordinates t) x : Set D) := by
  rw [ordered_profile_eq]
  exact selected_profile_closed w hm P hclosed hne hw _ t x

theorem ordered_query_correct (hcard : P.BoundedArity R)
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hw : IsIdempotent w) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (coordinates : List (Coordinate (variableWitness w hm P hclosed hne)))
    (t : ∀ j,ZMod (prime (variableWitness w hm P hclosed hne) j))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    NonlinkedPartialCoordinateMachine.query w hm solve (orderedPins w hm P hclosed hne coordinates t,raw) = true ↔
      ∃ (φ : P.vars → D) (hφ : φ ∈ P.Solutions),∀ j ∈ coordinateSet w hm P hclosed hne coordinates,
        flatten (variableWitness w hm P hclosed hne)
          (fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩) j = t j := by
  rw [NonlinkedPartialCoordinateMachine.query_correct w hm P hcard hclosed htables hw hcycle hnf hnl
    raw hraw _ (fun x _ => ordered_profile_closed w hm P hclosed hne hw coordinates t x) solve hIH,
    ordered_profile_eq]
  exact NonlinkedPartialCoordinateMachine.selected_satisfiable_iff w hm P hclosed hne _ t

end ImpDichotomy.Complexity.SelectedCoordinatePins
