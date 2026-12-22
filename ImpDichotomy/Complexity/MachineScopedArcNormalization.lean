import ImpDichotomy.Complexity.ScopedDomainRestoreCorrectness
import ImpDichotomy.Complexity.MachineScopedPreprocessing

/-! # Actual arc normalization returning the original scoped representation

The stabilized active-numbered domains are restored to the ambient slots.
Original variables and table lists remain byte-for-byte the same internal
data; inactive domains retain their old values. Rejection and the exact
changing-pass count are retained as explicit output fields.
-/

namespace ImpDichotomy.Complexity.ScopedArcNormalizationMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

abbrev Result := Bool × (ScopedInstanceMachine.Data (D := D) × ℕ)
def resultEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) finEncodingNatBool)

noncomputable def normalize (raw : ScopedInstanceMachine.Data (D := D)) : Result (D := D) :=
  let report := ScopedPreprocessingMachine.arc (R := R) raw
  (report.1,(ScopedDomainRestoreMachine.restore (raw,report.2.1),report.2.2))

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) (normalize (R := R)) := by
  have ha := ScopedPreprocessingMachine.arcComputableInPolyTime (D := D) (R := R)
  have hb := MachineComposition.comp ha (productFirstTotalComputableInPolyTime finEncodingBoolBool (ArcPropagationMachine.resultEncoding (D := D)))
  have ht := MachineComposition.comp ha (productSecondTotalComputableInPolyTime finEncodingBoolBool (ArcPropagationMachine.resultEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) finEncodingNatBool)
  have hn := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) finEncodingNatBool)
  have hr := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))) hd) ScopedDomainRestoreMachine.computableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hb
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hn)

noncomputable def normalizedDomains (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R) : CSP.Domains (Fin n) D :=
  ScopedDomainRestoreMachine.restoredDomains P
    (CSP.stabilize (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)).domains

theorem normalize_represents (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    ScopedInstanceMachine.Represents (P.withDomains (normalizedDomains P hcard)) (normalize (R := R) raw).2.1 := by
  have ha := ScopedPreprocessingMachine.arc_on_representation P hcard raw hraw
  rw [ArcConsistencyMachine.report_canonical] at ha
  change ScopedInstanceMachine.Represents _ (ScopedDomainRestoreMachine.restore (raw,(ScopedPreprocessingMachine.arc (R := R) raw).2.1))
  rw [ha]
  exact ScopedDomainRestoreMachine.restore_represents P raw hraw _

theorem normalizedDomains_inactive (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (x : Fin n) (hx : x∉P.vars) : normalizedDomains P hcard x=P.domains x :=
  ScopedDomainRestoreMachine.restoredDomains_inactive P _ x hx

theorem normalize_steps (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    (normalize (R := R) raw).2.2=
      (CSP.stabilize (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)).steps := by
  have ha := ScopedPreprocessingMachine.arc_on_representation P hcard raw hraw
  rw [ArcConsistencyMachine.report_canonical] at ha
  exact congrArg (fun output => output.2.2) ha

end ImpDichotomy.Complexity.ScopedArcNormalizationMachine
