import ImpDichotomy.Complexity.NonlinkedPrimeSource
import ImpDichotomy.Complexity.IndependentCoordinateInvariant

/-! # The actual nonlinked pin program queries the named original-solution image -/

namespace ImpDichotomy.Complexity.NonlinkedPrimeSource

open Algebra CSP LinearEquationDictionary LinearSolutionImage
open ActiveLinearCoordinateMachine ActiveLinearCoordinateNameMachine SelectedCoordinatePins

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem pinsCorrect
    (hcard : P.BoundedArity R)
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hw : IsIdempotent w) (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    IndependentCoordinateMachine.PinsCorrect (source w hm P hclosed hne p)
      (NonlinkedPartialCoordinateMachine.primeQuery p w hm solve) raw
      {name | name ∈ names w hm p raw} := by
  classical
  intro pins hallowed
  have hslots (i : Fin pins.length) : ∃ slot : PrimeSlot w hm P hclosed hne p,
      slotName w hm P hclosed hne p slot = (pins.get i).1 :=
    exists_slot w hm P hclosed hne p raw hraw (hallowed _ (List.get_mem pins i))
  choose coordinates hcoordinates using hslots
  let values : Fin pins.length → ZMod p := fun i => (pins.get i).2
  have hinput : namedValues w hm P hclosed hne p coordinates values = pins := by
    calc
      namedValues w hm P hclosed hne p coordinates values = List.ofFn (fun i => pins.get i) := by
        apply congrArg List.ofFn
        funext i
        exact Prod.ext (hcoordinates i) rfl
      _ = pins := List.ofFn_get pins
  have hactual := arbitrary_primeQuery_correct w hm P hclosed hne p hcard htables hw hcycle hnf hnl
    raw hraw coordinates values solve hIH
  rw [hinput] at hactual
  refine hactual.trans ?_
  constructor
  · rintro ⟨φ,hφ,hvalues⟩
    let a : Classes w P := fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩
    refine ⟨namedCoordinates w hm P hclosed hne p a,
      (mem_source_iff w hm P hclosed hne p _).mpr ⟨φ,hφ,rfl⟩,?_⟩
    intro pin hpin
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hpin
    rw [←hcoordinates i,namedCoordinates_at_slot]
    exact hvalues i
  · rintro ⟨v,hv,hpins⟩
    obtain ⟨φ,hφ,rfl⟩ := (mem_source_iff w hm P hclosed hne p v).mp hv
    refine ⟨φ,hφ,?_⟩
    intro i
    have he := hpins _ (List.get_mem pins i)
    rw [←hcoordinates i,namedCoordinates_at_slot] at he
    exact he

end ImpDichotomy.Complexity.NonlinkedPrimeSource
