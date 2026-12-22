import ImpDichotomy.Complexity.NonlinkedPrimeSourceQueries
import ImpDichotomy.Complexity.IndependentCoordinateImage
import ImpDichotomy.Complexity.MachineNonlinkedPrimeLearning

/-!
# Correctness of the actual nonlinked prime-coordinate learner

The compiled full fold enumerates the actual local coordinates, maintains
its own independent prefix, and stores literal learned rows. The flag
checks original satisfiability even when there are no coordinates, and
the rows describe exactly the corresponding original-solution projection.
-/

namespace ImpDichotomy.Complexity.NonlinkedPrimeLearningMachine

open Algebra CSP LinearEquationDictionary LinearSolutionImage
open ActiveLinearCoordinateMachine ActiveLinearCoordinateNameMachine
open IndependentCoordinateMachine NonlinkedPrimeSource

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}
variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (P : ScopedInstance (Fin n) D)
    (hcard : P.BoundedArity R)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ C ∈ P.constraints,IsSubuniverse (powerOperation w) (C.table : Set (C.scope → D)))
    (hne : P.NonemptyDomains) (hw : IsIdempotent w)
    (hcycle : P.IsCycleConsistent) (hnf : ¬P.IsFragmented) (hnl : ¬P.IsLinked)
    (p : ℕ) [Fact p.Prime]
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (alphabet : List (ZMod p)) (complete : ∀ z,z ∈ alphabet)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)

include hcard hclosed hne htables hw hcycle hnf hnl hraw hIH in
theorem runAll_flag_iff_satisfiable :
    (runAll p w hm alphabet solve raw).1 = true ↔ P.Solutions.Nonempty := by
  have hquery := pinsCorrect w hm P hclosed hne p hcard htables hw hcycle hnf hnl raw hraw solve hIH
  exact (checkedRun_flag_iff_nonempty alphabet _ (names w hm p raw) raw hquery).trans
    (source_nonempty_iff w hm P hclosed hne p)

include hcard htables hw hcycle hnf hnl hraw hIH complete in
theorem runAll_rows_iff_source_projection (v : PrimeCoordinatePinMachine.Name → ZMod p) :
    (runAll p w hm alphabet solve raw).1 = true ∧
      RowsHold (runAll p w hm alphabet solve raw).2.2.1 v ↔
        ∃ a ∈ source w hm P hclosed hne p,Agree (names w hm p raw) a v := by
  exact checkedRun_rows_iff_projection alphabet complete _ (names w hm p raw) raw
    (names_nodup w hm p P raw hraw) hm (source_closed w hm P hclosed hne p htables)
    (pinsCorrect w hm P hclosed hne p hcard htables hw hcycle hnf hnl raw hraw solve hIH) v

include hcard htables hw hcycle hnf hnl hraw hIH complete in
theorem runAll_rows_iff_original_projection (v : PrimeCoordinatePinMachine.Name → ZMod p) :
    (runAll p w hm alphabet solve raw).1 = true ∧
      RowsHold (runAll p w hm alphabet solve raw).2.2.1 v ↔
      ∃ (φ : P.vars → D) (hφ : φ ∈ P.Solutions),
        ∀ slot : PrimeSlot w hm P hclosed hne p,
          slotValue w hm P hclosed hne p (fun x => codeMap w P hclosed x ⟨φ x,hφ.1 x⟩) slot =
            v (slotName w hm P hclosed hne p slot) := by
  rw [runAll_rows_iff_source_projection w hm P hcard hclosed htables hne hw hcycle hnf hnl
    p raw hraw alphabet complete solve hIH]
  constructor
  · rintro ⟨a,ha,hagree⟩
    obtain ⟨φ,hφ,rfl⟩ := (mem_source_iff w hm P hclosed hne p a).mp ha
    refine ⟨φ,hφ,?_⟩
    intro slot
    simpa only [namedCoordinates_at_slot] using
      hagree _ (slotName_mem w hm P hclosed hne p raw hraw slot)
  · rintro ⟨φ,hφ,hslots⟩
    refine ⟨_,(mem_source_iff w hm P hclosed hne p _).mpr ⟨φ,hφ,rfl⟩,?_⟩
    intro name hname
    obtain ⟨slot,rfl⟩ := exists_slot w hm P hclosed hne p raw hraw hname
    rw [namedCoordinates_at_slot]
    exact hslots slot

include hcard htables hw hcycle hnf hnl hraw hIH complete in
theorem runAll_prefixInvariant (hsat : P.Solutions.Nonempty) :
    PrefixInvariant (source w hm P hclosed hne p) (names w hm p raw)
      (runAll p w hm alphabet solve raw).2 := by
  have hquery := pinsCorrect w hm P hclosed hne p hcard htables hw hcycle hnf hnl raw hraw solve hIH
  have hsource := (source_nonempty_iff w hm P hclosed hne p).mpr hsat
  have hflag := (checkedRun_flag_iff_nonempty alphabet _ (names w hm p raw) raw hquery).mpr hsource
  have hempty : NonlinkedPartialCoordinateMachine.primeQuery p w hm solve ([],raw) = true := hflag
  simpa only [runAll,run,checkedRun,hempty,if_true] using
    run_prefixInvariant alphabet complete _ (names w hm p raw) raw
      (names_nodup w hm p P raw hraw) hsource hm (source_closed w hm P hclosed hne p htables) hquery

end ImpDichotomy.Complexity.NonlinkedPrimeLearningMachine
