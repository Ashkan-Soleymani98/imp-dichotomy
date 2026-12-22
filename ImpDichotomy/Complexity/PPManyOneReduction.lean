import ImpDichotomy.Complexity.PPExpansionCorrectness
import ImpDichotomy.Complexity.EqualityManyOneReduction

/-!
# Actual polynomial-time pp substitution on binary languages

Validation, parsing, exact fresh-copy expansion, writing, and equality
elimination are all actual finite-machine programs. Malformed source
strings map to the malformed empty string. The final target uses only Γ.
The pp gadgets are fixed preprocessing parameters, not runtime oracles.
-/

namespace ImpDichotomy.Complexity.PPSubstitutionBinary

open Turing Computability MachineComposition Reduction Reduction.PPSubstitution

variable {D : Type} [Fintype D] {Γ Δ : Language D}

def candidate (gadgets : Gadgets Γ Δ) (bits : Bits) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode
    (PPExpansionMachine.transform (PPExpansionMachine.gadgetTable gadgets) Γ.relationCount
      ((BinaryInput.Unbounded.inputCodec.decode bits).getD ([], ([], []))))

noncomputable def candidateComputableInPolyTime (gadgets : Gadgets Γ Δ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (candidate gadgets) := by
  have hd := MachineComposition.comp UnboundedParserMachine.decodeComputableInPolyTime
    (optionGetDComputableInPolyTime UnboundedParserMachine.inputEncoding ([], ([], [])))
  have ht := MachineComposition.comp hd
    (PPExpansionMachine.computableInPolyTime (PPExpansionMachine.gadgetTable gadgets) Γ.relationCount)
  exact MachineComposition.comp ht UnboundedEncoderMachine.computableInPolyTime

noncomputable def map (gadgets : Gadgets Γ Δ) (bits : Bits) : Bits :=
  if InputValidationMachine.bitsCheck Δ 0 bits then candidate gadgets bits else []

noncomputable def computableInPolyTime (gadgets : Gadgets Γ Δ) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (map gadgets) :=
  ConditionalMachine.branchComputableInPolyTime bitsEncoding bitsEncoding false
    (InputValidationMachine.bitsComputableInPolyTime Δ 0)
    (candidateComputableInPolyTime gadgets)
    (constantEncodedComputableInPolyTime bitsEncoding bitsEncoding [])

theorem map_on_input (gadgets : Gadgets Γ Δ) (q : Input Δ 0) :
    map gadgets ((BinaryInput.inputCodec Δ 0).encode q) =
      (BinaryInput.inputCodec (Algorithm.NumberedEqualities.language Γ) 0).encode (input gadgets q) := by
  rw [map, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  rw [BinaryInput.Unbounded.input_encode_erase Δ 0 q]
  simp only [candidate, PrefixCodec.decode_encode, Option.getD_some]
  rw [PPExpansionMachine.transform_erased, ← BinaryInput.Unbounded.input_encode_erase]

theorem map_on_malformed (gadgets : Gadgets Γ Δ) (bits : Bits)
    (h : (BinaryInput.inputCodec Δ 0).decode bits = none) : map gadgets bits = [] := by
  rw [map, InputValidationMachine.bitsCheck_eq, h]
  rfl

theorem correct (gadgets : Gadgets Γ Δ)
    (hdef : ∀ r, (gadgets r).relation = (Δ.table r : Set (Fin (Δ.arity r) → D))) (bits : Bits) :
    bits ∈ CSPBinary.satisfiabilityLanguage Δ ↔
      map gadgets bits ∈ CSPBinary.satisfiabilityLanguage (Algorithm.NumberedEqualities.language Γ) := by
  cases hq : (BinaryInput.inputCodec Δ 0).decode bits with
  | none =>
    rw [map_on_malformed gadgets bits hq]
    have hempty : (BinaryInput.inputCodec (Algorithm.NumberedEqualities.language Γ) 0).decode [] = none := rfl
    simp only [CSPBinary.satisfiabilityLanguage, Set.mem_setOf_eq, hq, hempty,
      reduceCtorEq, false_and, exists_false]
  | some q =>
    have heq := (BinaryInput.input_decode_eq_some_iff Δ 0 bits q).mp hq
    rw [heq, CSPBinary.encode_mem_satisfiabilityLanguage, map_on_input,
      CSPBinary.encode_mem_satisfiabilityLanguage]
    exact (input_satisfiable_iff gadgets hdef q).symm

noncomputable def equalityReduction (gadgets : Gadgets Γ Δ)
    (hdef : ∀ r, (gadgets r).relation = (Δ.table r : Set (Fin (Δ.arity r) → D))) :
    ManyOneReduction (CSPBinary.satisfiabilityLanguage Δ)
      (CSPBinary.satisfiabilityLanguage (Algorithm.NumberedEqualities.language Γ)) where
  map := map gadgets
  time := ⟨computableInPolyTime gadgets⟩
  correct := correct gadgets hdef

noncomputable def reduction (gadgets : Gadgets Γ Δ)
    (hdef : ∀ r, (gadgets r).relation = (Δ.table r : Set (Fin (Δ.arity r) → D))) :
    ManyOneReduction (CSPBinary.satisfiabilityLanguage Δ) (CSPBinary.satisfiabilityLanguage Γ) :=
  (equalityReduction gadgets hdef).trans (EqualityEliminationBinary.reduction Γ)

theorem exists_reduction_of_ppDefinable
    (h : ∀ r : Fin Δ.relationCount, PPDefinable Γ (Δ.table r : Set (Fin (Δ.arity r) → D))) :
    Nonempty (ManyOneReduction (CSPBinary.satisfiabilityLanguage Δ) (CSPBinary.satisfiabilityLanguage Γ)) := by
  classical
  choose gadgets hdef using h
  exact ⟨reduction gadgets hdef⟩

end ImpDichotomy.Complexity.PPSubstitutionBinary
