import ImpDichotomy.Complexity.MachineSingletonReduction
import ImpDichotomy.Complexity.SpanFailureConstruction

/-!
# The literal total binary many-one pin-removal reduction

Every source bit word is covered. The input language is the ordinary CSP
language of the partial singleton expansion, including the explicit malformed
word convention. Runtime is supplied by the constructed machine; source
NP-hardness is a separate remaining theorem.
-/

namespace ImpDichotomy.Complexity.SingletonReductionMachine

open Algorithm.NumberedConstants Reduction

variable {D : Type} [Fintype D] [DecidableEq D] {Γ : Language D} {b k d : ℕ}

theorem candidate_on_input (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (G : SparsePolynomial D d) (q : Input (language Γ values) 0) :
    candidate Γ values enumeration default G ((BinaryInput.inputCodec (language Γ values) 0).encode q) =
      (BinaryInput.inputCodec Γ d).encode (NumberedPinRemoval.input enumeration
        (SingletonSource.baseInput values q) (SingletonSource.pins values q.constraints) G) := by
  rw [BinaryInput.Unbounded.input_encode_erase (language Γ values) 0 q]
  simp only [candidate, PrefixCodec.decode_encode, Option.getD_some]
  rw [SingletonSplitMachine.extract_erased]
  have hraw := PinRemovalMachine.erase_input enumeration (SingletonSource.baseInput values q)
    (SingletonSource.pins values q.constraints) G
  exact (congrArg BinaryInput.Unbounded.inputCodec.encode hraw).symm.trans
    (BinaryInput.Unbounded.input_encode_erase Γ d _).symm

theorem map_on_input (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (G : SparsePolynomial D d) (q : Input (language Γ values) 0) :
    map Γ values enumeration default G ((BinaryInput.inputCodec (language Γ values) 0).encode q) =
      (BinaryInput.inputCodec Γ d).encode (NumberedPinRemoval.input enumeration
        (SingletonSource.baseInput values q) (SingletonSource.pins values q.constraints) G) := by
  rw [map, InputValidationMachine.bitsCheck_eq, BinaryInput.input_decode_encode]
  simp only [Option.isSome_some, if_true]
  exact candidate_on_input values enumeration default G q

theorem map_on_malformed (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (G : SparsePolynomial D d) (bits : Bits)
    (h : (BinaryInput.inputCodec (language Γ values) 0).decode bits = none) :
    map Γ values enumeration default G bits = yesBits := by
  rw [map, InputValidationMachine.bitsCheck_eq, h]
  rfl

theorem correct (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (G : SparsePolynomial D d) (label : D → ℚ) (e : endomorphisms Γ)
    (hvalues : ∀ i, values i ∈ Set.range e.val)
    (hidentity : MvPolynomial.eval label G.toMvPolynomial ≠ 0)
    (hrecovery : ∀ h : endomorphisms Γ,
      MvPolynomial.eval (label ∘ h.val) G.toMvPolynomial ≠ 0 →
        ∃ t : endomorphisms Γ, ∀ a ∈ Set.range e.val, t.val (h.val a) = a)
    (bits : Bits) :
    bits ∈ CSPBinary.unsatisfiabilityLanguage (language Γ values) ↔
      map Γ values enumeration default G bits ∈ BinaryInput.membershipLanguage Γ d label := by
  cases hq : (BinaryInput.inputCodec (language Γ values) 0).decode bits with
  | none =>
    rw [map_on_malformed values enumeration default G bits hq]
    exact ⟨fun _ => yesBits_mem Γ d label,
      fun _ => CSPBinary.malformed_mem_unsatisfiabilityLanguage (language Γ values) bits hq⟩
  | some q =>
    have heq : bits = (BinaryInput.inputCodec (language Γ values) 0).encode q :=
      (BinaryInput.input_decode_eq_some_iff (language Γ values) 0 bits q).mp hq
    rw [heq, CSPBinary.encode_mem_unsatisfiabilityLanguage, map_on_input,
      BinaryInput.encode_mem_membershipLanguage]
    have hpins : ∀ x a, (x, a) ∈ SingletonSource.pins values q.constraints → a ∈ Set.range e.val := by
      intro x a ha
      obtain ⟨i, hi⟩ := SingletonSource.pins_values values q (x, a) ha
      obtain ⟨z, hz⟩ := hvalues i
      exact ⟨z, hz.trans hi⟩
    exact (not_congr (SingletonSource.satisfiable_iff values q)).trans
      (NumberedPinRemoval.unsatisfiable_iff_mem enumeration (SingletonSource.baseInput values q)
        (SingletonSource.pins values q.constraints) G label e hpins hidentity hrecovery)

noncomputable def reduction (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (G : SparsePolynomial D d) (label : D → ℚ) (e : endomorphisms Γ)
    (hvalues : ∀ i, values i ∈ Set.range e.val)
    (hidentity : MvPolynomial.eval label G.toMvPolynomial ≠ 0)
    (hrecovery : ∀ h : endomorphisms Γ,
      MvPolynomial.eval (label ∘ h.val) G.toMvPolynomial ≠ 0 →
        ∃ t : endomorphisms Γ, ∀ a ∈ Set.range e.val, t.val (h.val a) = a) :
    ManyOneReduction (CSPBinary.unsatisfiabilityLanguage (language Γ values))
      (BinaryInput.membershipLanguage Γ d label) where
  map := map Γ values enumeration default G
  time := ⟨computableInPolyTime Γ values enumeration default G⟩
  correct := correct values enumeration default G label e hvalues hidentity hrecovery

theorem output_valid (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (G : SparsePolynomial D d) (bits : Bits) :
    ∃ q : Input Γ d, (BinaryInput.inputCodec Γ d).decode (map Γ values enumeration default G bits) = some q := by
  cases hq : (BinaryInput.inputCodec (language Γ values) 0).decode bits with
  | none =>
    refine ⟨zeroInput Γ d, ?_⟩
    rw [map_on_malformed values enumeration default G bits hq, yesBits_eq Γ d, BinaryInput.input_decode_encode]
  | some q =>
    have heq := (BinaryInput.input_decode_eq_some_iff (language Γ values) 0 bits q).mp hq
    rw [heq, map_on_input, BinaryInput.input_decode_encode]
    exact ⟨_, rfl⟩

theorem output_degree_bound (values : Fin b → D) (enumeration : D ≃ Fin k) (default : D)
    (G : SparsePolynomial D d) (bits : Bits) :
    ∃ q : Input Γ d, (BinaryInput.inputCodec Γ d).decode (map Γ values enumeration default G bits) = some q ∧
      q.polynomial.toMvPolynomial.totalDegree ≤ d := by
  obtain ⟨q, hq⟩ := output_valid values enumeration default G bits
  exact ⟨q, hq, SparsePolynomial.totalDegree_toMvPolynomial_le q.polynomial⟩

/-- Span failure alone supplies a genuine total bit-string many-one reduction
for every selected collection of named values contained in its image. -/
theorem not_spanCondition_gives_manyOne (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k)
    (default : D) (label : D → ℚ) (hspan : ¬SpanCondition Γ d label) :
    ∃ e : endomorphisms Γ, ¬Covered Γ e ∧
      ∀ (b : ℕ) (values : Fin b → D), (∀ i, values i ∈ Set.range e.val) →
        Nonempty (ManyOneReduction (CSPBinary.unsatisfiabilityLanguage (language Γ values))
          (BinaryInput.membershipLanguage Γ d label)) := by
  obtain ⟨e, g, hnotcovered, hdegree, hidentity, hrecovery⟩ :=
    not_spanCondition_gives_pinRecovery_data Γ d label hspan
  obtain ⟨G, hG⟩ := exists_sparse_presentation g hdegree
  refine ⟨e, hnotcovered, ?_⟩
  intro b values hvalues
  refine ⟨reduction values enumeration default G label e hvalues ?_ ?_⟩
  · simpa only [hG] using hidentity
  · intro h hh
    exact hrecovery h (by simpa only [hG] using hh)

theorem not_spanCondition_gives_generated_manyOne [Nonempty D]
    (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k) (default : D) (label : D → ℚ)
    (hl : Function.Injective label) (hspan : ¬SpanCondition Γ d label) :
    ∃ e : endomorphisms Γ, ¬Covered Γ e ∧
      ∀ (b : ℕ) (values : Fin b → D), (∀ i, values i ∈ Set.range e.val) →
        Nonempty (ManyOneReduction (CSPBinary.unsatisfiabilityLanguage (language Γ values))
          (BinaryInput.generatedMembershipLanguage Γ d label)) := by
  rw [BinaryInput.generatedMembershipLanguage_eq Γ d label hl]
  exact not_spanCondition_gives_manyOne Γ d enumeration default label hspan

end ImpDichotomy.Complexity.SingletonReductionMachine
