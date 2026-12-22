import ImpDichotomy.Complexity.MachineNumberedPins
import ImpDichotomy.Complexity.CSPInputLanguage

/-! # Actual pinned solving from a concrete singleton-CSP decider

The original query is cleared before writing the pinned instance, so the CSP
input has degree zero even when the original membership query has positive
degree. All original declarations and constraints remain. The supplied
Boolean decider is required to have an actual polynomial TM2 certificate.
-/

namespace ImpDichotomy.Complexity.PinnedSolverMachine

open Turing Computability MachineComposition Algorithm.NumberedSingletons

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : Language D}

def zeroInput (q : Input Γ d) : Input Γ 0 := ⟨q.declarations,q.constraints,⟨[]⟩⟩

def clear (raw : BinaryInput.Unbounded.InputData) : BinaryInput.Unbounded.InputData := (raw.1,(raw.2.1,[]))

noncomputable def clearComputableInPolyTime :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding UnboundedParserMachine.inputEncoding clear := by
  let ed := UnboundedParserMachine.declarationEncoding
  let ec := UnboundedParserMachine.constraintListEncoding
  let et := UnboundedParserMachine.termListEncoding
  have hd := productFirstTotalComputableInPolyTime ed (ProductMachine.encoding ec et)
  have hc := MachineComposition.comp (productSecondTotalComputableInPolyTime ed (ProductMachine.encoding ec et))
    (productFirstTotalComputableInPolyTime ec et)
  have ht := constantEncodedComputableInPolyTime UnboundedParserMachine.inputEncoding et []
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc ht)

def encodePinned (Γ : Language D) (domain : D ≃ Fin k) (pair : List (ℕ × D) × BinaryInput.Unbounded.InputData) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode (rawPinInput Γ domain (clear pair.2,pair.1))

noncomputable def encodePinnedComputableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) :
    TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) UnboundedParserMachine.inputEncoding)
      bitsEncoding (encodePinned Γ domain) := by
  have hp := productFirstTotalComputableInPolyTime (NumberedPinMachine.pinsEncoding (D := D)) UnboundedParserMachine.inputEncoding
  have hr := MachineComposition.comp (productSecondTotalComputableInPolyTime (NumberedPinMachine.pinsEncoding (D := D))
    UnboundedParserMachine.inputEncoding) clearComputableInPolyTime
  simpa only [Function.comp_def,encodePinned] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hp) (NumberedPinMachine.encodeComputableInPolyTime Γ domain)

def solve (Γ : Language D) (domain : D ≃ Fin k) (decider : Bits → Bool)
    (pair : List (ℕ × D) × BinaryInput.Unbounded.InputData) : Bool := decider (encodePinned Γ domain pair)

noncomputable def computableInPolyTime (Γ : Language D) (domain : D ≃ Fin k) (decider : Bits → Bool)
    (htime : TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool decider) :
    TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) UnboundedParserMachine.inputEncoding)
      finEncodingBoolBool (solve Γ domain decider) :=
  MachineComposition.comp (encodePinnedComputableInPolyTime Γ domain) htime

omit [Fintype D] in
theorem encodePinned_erased (domain : D ≃ Fin k) (q : Input Γ d) (pins : List (Fin q.declarations.length × D)) :
    encodePinned Γ domain (pins.map (fun p => (p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q) =
      (BinaryInput.inputCodec (language Γ domain) 0).encode (pinInput domain (zeroInput q) pins) := by
  change BinaryInput.Unbounded.inputCodec.encode
    (rawPinInput Γ domain (BinaryInput.Unbounded.eraseInput (zeroInput q),pins.map (fun p => (p.1.val,p.2)))) = _
  exact (congrArg BinaryInput.Unbounded.inputCodec.encode (erase_pinInput domain (zeroInput q) pins).symm).trans
    (BinaryInput.Unbounded.input_encode_erase _ _ _).symm

omit [Fintype D] in
theorem solve_correct (domain : D ≃ Fin k) (decider : Bits → Bool)
    (hdecider : ∀ bits,decider bits=true ↔ bits ∈ CSPBinary.satisfiabilityLanguage (language Γ domain))
    (q : Input Γ d) (pins : List (Fin q.declarations.length × D)) :
    solve Γ domain decider (pins.map (fun p => (p.1.val,p.2)),BinaryInput.Unbounded.eraseInput q)=true ↔
      Reduction.PinListSatisfiable q.instance pins := by
  rw [solve,hdecider,encodePinned_erased,CSPBinary.encode_mem_satisfiabilityLanguage]
  constructor
  · rintro ⟨assignment,h⟩
    exact ⟨assignment,(pinInput_solution_iff domain (zeroInput q) pins assignment).mp h⟩
  · rintro ⟨assignment,h⟩
    exact ⟨assignment,(pinInput_solution_iff domain (zeroInput q) pins assignment).mpr h⟩

end ImpDichotomy.Complexity.PinnedSolverMachine
