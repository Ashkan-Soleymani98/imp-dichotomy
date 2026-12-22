import ImpDichotomy.Reduction.CorePinRemoval
import ImpDichotomy.Complexity.SingletonManyOneReduction
import ImpDichotomy.Complexity.BooleanManyOneReduction

/-! # Actual removal of named constants from finite-core CSPs

A checked binary pin-consistency program gates the checked canonical
pin-removal writer. Consistent valid source inputs produce the typed
zero-query pin-removal instance. Conflicting pins and malformed words map
to the malformed empty word, excluded from the target SAT language.
No unsatisfiable gadget, runtime premise, or source-hardness premise occurs.
-/

namespace ImpDichotomy.Complexity.CoreConstantsBinary

open Turing Computability MachineComposition Algorithm.NumberedConstants Reduction

variable {D : Type} [Fintype D] [DecidableEq D] {b k : ℕ}

def consistentBits (Γ : Language D) (values : Fin b → D) (default : D) (bits : Bits) : Bool :=
  PinConsistencyMachine.check (SingletonSplitMachine.extract Γ.relationCount values default
    ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([],([],[])))).2

noncomputable def consistentBitsComputableInPolyTime (Γ : Language D) (values : Fin b → D) (default : D) :
    TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool (consistentBits Γ values default) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([],([],[])))
  have hs := MachineComposition.comp hd (SingletonSplitMachine.computableInPolyTime Γ.relationCount values default)
  have hp := MachineComposition.comp hs (productSecondTotalComputableInPolyTime UnboundedParserMachine.inputEncoding
    (NumberedPinMachine.pinsEncoding (D := D)))
  simpa only [Function.comp_def,consistentBits] using MachineComposition.comp hp PinConsistencyMachine.computableInPolyTime

theorem consistentBits_on_input (Γ : Language D) (values : Fin b → D) (default : D)
    (q : Input (language Γ values) 0) :
    consistentBits Γ values default ((BinaryInput.inputCodec (language Γ values) 0).encode q)=true ↔
      PinListConsistent (SingletonSource.pins values q.constraints) := by
  rw [BinaryInput.Unbounded.input_encode_erase]
  simp only [consistentBits,PrefixCodec.decode_encode,Option.getD_some,SingletonSplitMachine.extract_erased]
  exact NumberedPinRemoval.check_erased_eq_true_iff (SingletonSource.baseInput values q)
    (SingletonSource.pins values q.constraints)

noncomputable def map (Γ : Language D) (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D) (bits : Bits) : Bits :=
  if InputValidationMachine.bitsCheck (language Γ values) 0 bits then
    if consistentBits Γ values default bits then
      SingletonReductionMachine.candidate Γ values enumeration default (NumberedPinRemoval.zeroQuery D 0) bits
    else []
  else []

noncomputable def computableInPolyTime (Γ : Language D) (values : Fin b → D)
    (enumeration : D ≃ Fin k) (default : D) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map Γ values enumeration default) := by
  have hc := SingletonReductionMachine.candidateComputableInPolyTime Γ values enumeration default
    (NumberedPinRemoval.zeroQuery D 0)
  have hz := constantEncodedComputableInPolyTime bitsEncoding bitsEncoding []
  have hvalid := ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (consistentBitsComputableInPolyTime Γ values default) hc hz
  exact ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (InputValidationMachine.bitsComputableInPolyTime (language Γ values) 0) hvalid hz

theorem map_on_consistent_input (Γ : Language D) (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (q : Input (language Γ values) 0) (hc : PinListConsistent (SingletonSource.pins values q.constraints)) :
    map Γ values enumeration default ((BinaryInput.inputCodec (language Γ values) 0).encode q) =
      (BinaryInput.inputCodec Γ 0).encode (NumberedPinRemoval.input enumeration (SingletonSource.baseInput values q)
        (SingletonSource.pins values q.constraints) (NumberedPinRemoval.zeroQuery D 0)) := by
  have hflag := (consistentBits_on_input Γ values default q).mpr hc
  rw [map,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true,hflag]
  exact SingletonReductionMachine.candidate_on_input values enumeration default (NumberedPinRemoval.zeroQuery D 0) q

theorem map_on_conflicting_input (Γ : Language D) (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (q : Input (language Γ values) 0) (hc : ¬PinListConsistent (SingletonSource.pins values q.constraints)) :
    map Γ values enumeration default ((BinaryInput.inputCodec (language Γ values) 0).encode q)=[] := by
  have hflag : consistentBits Γ values default ((BinaryInput.inputCodec (language Γ values) 0).encode q)=false :=
    Bool.eq_false_iff.mpr (fun h => hc ((consistentBits_on_input Γ values default q).mp h))
  rw [map,InputValidationMachine.bitsCheck_eq,BinaryInput.input_decode_encode]
  simp only [Option.isSome_some,if_true,hflag,Bool.false_eq_true,if_false]

omit [Fintype D] in
theorem map_on_malformed (Γ : Language D) (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (bits : Bits) (h:(BinaryInput.inputCodec (language Γ values) 0).decode bits=none) :
    map Γ values enumeration default bits=[] := by
  rw [map,InputValidationMachine.bitsCheck_eq,h]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem source_unsatisfiable_of_conflicting (Γ : Language D) (values : Fin b → D)
    (q : Input (language Γ values) 0) (hc : ¬PinListConsistent (SingletonSource.pins values q.constraints)) :
    ¬q.instance.Solutions.Nonempty := by
  intro hsat
  exact hc (consistent_of_pinListSatisfiable (SingletonSource.baseInput values q).instance
    (SingletonSource.pins values q.constraints) ((SingletonSource.satisfiable_iff values q).mp hsat))

theorem correct (Γ : Language D) (hcore : IsCore Γ) (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (bits : Bits) : bits ∈ CSPBinary.satisfiabilityLanguage (language Γ values) ↔
      map Γ values enumeration default bits ∈ CSPBinary.satisfiabilityLanguage Γ := by
  cases hq : (BinaryInput.inputCodec (language Γ values) 0).decode bits with
  | none =>
    rw [map_on_malformed Γ values enumeration default bits hq]
    have hempty : (BinaryInput.inputCodec Γ 0).decode []=none := rfl
    simp only [CSPBinary.satisfiabilityLanguage,Set.mem_setOf_eq,hq,hempty,reduceCtorEq,false_and,exists_false]
  | some q =>
    have heq := (BinaryInput.input_decode_eq_some_iff (language Γ values) 0 bits q).mp hq
    rw [heq]
    by_cases hc : PinListConsistent (SingletonSource.pins values q.constraints)
    · rw [map_on_consistent_input Γ values enumeration default q hc,
        CSPBinary.encode_mem_satisfiabilityLanguage,CSPBinary.encode_mem_satisfiabilityLanguage]
      exact (SingletonSource.satisfiable_iff values q).trans
        (hcore.numberedPinRemoval_satisfiable_iff enumeration (SingletonSource.baseInput values q)
          (SingletonSource.pins values q.constraints) hc (NumberedPinRemoval.zeroQuery D 0)).symm
    · rw [map_on_conflicting_input Γ values enumeration default q hc,CSPBinary.encode_mem_satisfiabilityLanguage]
      have hempty : (BinaryInput.inputCodec Γ 0).decode []=none := rfl
      exact iff_of_false (source_unsatisfiable_of_conflicting Γ values q hc)
        (by simp only [CSPBinary.satisfiabilityLanguage,Set.mem_setOf_eq,hempty,reduceCtorEq,false_and,exists_false,not_false_eq_true])

noncomputable def reduction (Γ : Language D) (hcore : IsCore Γ) (values : Fin b → D)
    (enumeration : D ≃ Fin k) (default : D) :
    ManyOneReduction (CSPBinary.satisfiabilityLanguage (language Γ values)) (CSPBinary.satisfiabilityLanguage Γ) where
  map := map Γ values enumeration default
  time := ⟨computableInPolyTime Γ values enumeration default⟩
  correct := correct Γ hcore values enumeration default

/-- Every fixed Boolean CSP reduces to the CSP of a non-Taylor finite core.
The independent NP-complete Boolean source theorem is not assumed here. -/
theorem exists_boolean_reduction (Γ : Language D) (hcore : IsCore Γ) (enumeration : D ≃ Fin k) (default : D)
    (hnot : ¬HasTaylor Γ) (Δ : Language (Fin 2)) :
    Nonempty (ManyOneReduction (CSPBinary.satisfiabilityLanguage Δ) (CSPBinary.satisfiabilityLanguage Γ)) := by
  obtain ⟨r⟩ := BooleanInterpretationBinary.exists_nonTaylor_numbered_reduction Γ enumeration hnot Δ
  exact ⟨r.trans (reduction Γ hcore enumeration.symm enumeration default)⟩

theorem exists_boolean_reduction_of_nonempty [Nonempty D] (Γ : Language D) (hcore : IsCore Γ)
    (enumeration : D ≃ Fin k) (hnot : ¬HasTaylor Γ) (Δ : Language (Fin 2)) :
    Nonempty (ManyOneReduction (CSPBinary.satisfiabilityLanguage Δ) (CSPBinary.satisfiabilityLanguage Γ)) := by
  classical
  exact exists_boolean_reduction Γ hcore enumeration (Classical.choice inferInstance) hnot Δ

end ImpDichotomy.Complexity.CoreConstantsBinary
