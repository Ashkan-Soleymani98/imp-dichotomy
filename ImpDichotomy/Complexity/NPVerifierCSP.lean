import ImpDichotomy.Complexity.NPVerifierInputProtocolCorrectness

/-!
# Exact finite CSPs for actual NP verifier witnesses

The language depends only on the fixed actual verifier. The instance
depends on the input word and polynomial clock, not on the chosen
certificate. Its solutions are exactly accepted bounded certificates.
The binary writer/runtime proof is a separate remaining obligation.
-/

namespace ImpDichotomy.Complexity.NPVerifierTableau

open Turing Computability TM2Micro

variable {verify : Bits × Bits → Bool}

theorem height_room (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (n : ℕ) :
    n+q.eval n+1 ≤ height q hverify n := Nat.le_add_right _ _

noncomputable def verifierInstance (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    Instance (TableauCSP.language hverify.tm)
      (TableauCSP.Var (height q hverify x.length) (microClock q hverify x.length)) :=
  TableauCSP.constrainedInstance hverify.tm (height q hverify x.length) (microClock q hverify x.length)
    (initialControl hverify) (allowedColumns hverify x (q.eval x.length) (height q hverify x.length))
    (certificateAdjacent hverify)
    (certificatePairs x.length (q.eval x.length) (height q hverify x.length) (height_room q hverify x.length))
    (hverify.outputAlphabet.symm true)

theorem verifierInstance_satisfiable_iff (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    (verifierInstance q hverify x).Solutions.Nonempty ↔
      ∃ certificate : Bits, certificate.length ≤ q.eval x.length ∧ verify (x,certificate) = true := by
  unfold verifierInstance
  rw [TableauCSP.constrained_satisfiable_iff]
  constructor
  · rintro ⟨P,hwell,hs,ha,hp,haccept⟩
    obtain ⟨certificate,hc,hinit⟩ :=
      (initial_protocol_iff hverify x (q.eval x.length) (height q hverify x.length)
        (height_room q hverify x.length) P).mp ⟨hs,ha,hp⟩
    exact ⟨certificate,hc,(accepted_iff q hverify x certificate hc).mp ⟨P,hinit,hwell,haccept⟩⟩
  · rintro ⟨certificate,hc,hv⟩
    obtain ⟨P,hinit,hwell,haccept⟩ := (accepted_iff q hverify x certificate hc).mpr hv
    obtain ⟨hs,ha,hp⟩ :=
      (initial_protocol_iff hverify x (q.eval x.length) (height q hverify x.length)
        (height_room q hverify x.length) P).mpr ⟨certificate,hc,hinit⟩
    exact ⟨P,hwell,hs,ha,hp,haccept⟩

noncomputable def variablePolynomial (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : Polynomial ℕ :=
  (microClockPolynomial q hverify + 1) * (heightPolynomial q hverify + 2)

theorem verifier_variable_count (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    Fintype.card (TableauCSP.Var (height q hverify x.length) (microClock q hverify x.length)) =
      (variablePolynomial q hverify).eval x.length := by
  rw [TableauCSP.variable_count,microClock_eq_eval,height_eq_eval]
  simp [variablePolynomial]

theorem language_iff_verifierCSP (L : DecisionLanguage) (q : Polynomial ℕ)
    (verify : Bits × Bits → Bool) (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (hL : ∀ x, x ∈ L ↔ ∃ certificate : Bits,
      certificate.length ≤ q.eval x.length ∧ verify (x,certificate) = true) (x : Bits) :
    x ∈ L ↔ (verifierInstance q hverify x).Solutions.Nonempty :=
  (hL x).trans (verifierInstance_satisfiable_iff q hverify x).symm

theorem exists_verifierCSP_of_inNP (L : DecisionLanguage) (hL : InNP L) :
    ∃ (q : Polynomial ℕ) (verify : Bits × Bits → Bool)
      (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify),
      ∀ x, x ∈ L ↔ (verifierInstance q hverify x).Solutions.Nonempty := by
  obtain ⟨q,verify,⟨hverify⟩,h⟩ := hL
  exact ⟨q,verify,hverify,language_iff_verifierCSP L q verify hverify h⟩

end ImpDichotomy.Complexity.NPVerifierTableau
