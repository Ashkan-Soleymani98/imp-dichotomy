import ImpDichotomy.Complexity.ScopedPaletteSemantics
import ImpDichotomy.Complexity.MachineCycleConsistency

/-! # Actual consistency programs on recursively supplied scoped tables

The arity bound and finite carrier determine one fixed palette program. The
varying active-variable list, table rows and domains remain stack data. Exact
agreement with the existing ordinary consistency algorithms is proved for
every representation of a bounded-arity scoped instance.
-/

namespace ImpDichotomy.Complexity.ScopedPreprocessingMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

noncomputable def arc (raw : ScopedInstanceMachine.Data (D := D)) : ArcConsistencyMachine.Result (D := D) :=
  ArcConsistencyMachine.report (RelationPaletteMachine.language D R) (ScopedPaletteMachine.ordinary (R := R) raw)

noncomputable def arcComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (ArcConsistencyMachine.resultEncoding (D := D)) (arc (R := R)) :=
  MachineComposition.comp ScopedPaletteMachine.computableInPolyTime
    (ArcConsistencyMachine.reportComputableInPolyTime (RelationPaletteMachine.language D R))

noncomputable def cycle (raw : ScopedInstanceMachine.Data (D := D)) : CycleConsistencyMachine.Result (D := D) :=
  CycleConsistencyMachine.report (RelationPaletteMachine.language D R) (ScopedPaletteMachine.ordinary (R := R) raw)

noncomputable def cycleComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (CycleConsistencyMachine.resultEncoding (D := D)) (cycle (R := R)) :=
  MachineComposition.comp ScopedPaletteMachine.computableInPolyTime
    (CycleConsistencyMachine.reportComputableInPolyTime (RelationPaletteMachine.language D R))

theorem arc_on_representation (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    arc (R := R) raw=ArcConsistencyMachine.report (RelationPaletteMachine.language D R)
      ((ScopedPaletteMachine.numberedInstance P hcard).constraints.map BinaryInput.Unbounded.eraseConstraint,
        List.ofFn (ScopedPaletteMachine.numberedDomains P)) := by
  rw [arc,ScopedPaletteMachine.ordinary_numberedInstance P hcard raw hraw]

theorem cycle_on_representation (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    cycle (R := R) raw=CycleConsistencyMachine.codeResult Fin.val
      (CSP.checkFiniteCycleConsistency (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)) := by
  rw [cycle,ScopedPaletteMachine.ordinary_numberedInstance P hcard raw hraw,CycleConsistencyMachine.report_canonical]

theorem cycle_rejection_sound (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hreject : (cycle (R := R) raw).1=true) : ¬P.Solutions.Nonempty := by
  have hnone := CycleConsistencyMachine.report_rejection_sound (ScopedPaletteMachine.numberedInstance P hcard)
    (ScopedPaletteMachine.numberedDomains P) (by
      simpa only [cycle,ScopedPaletteMachine.ordinary_numberedInstance P hcard raw hraw] using hreject)
  exact fun h => hnone ((ScopedPaletteMachine.numberedInstance_satisfiable_iff P hcard).mpr h)

end ImpDichotomy.Complexity.ScopedPreprocessingMachine
