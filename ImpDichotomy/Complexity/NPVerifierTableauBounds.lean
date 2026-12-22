import ImpDichotomy.Complexity.MachineTableauAcceptance
import ImpDichotomy.Complexity.MachineSerial

/-!
# A common polynomial tableau clock for all bounded NP certificates

Certificate lengths remain bounded above, not fixed. The actual verifier
time bound is enlarged monotonically to the maximum permitted encoded
pair length. The primitive overhead and stack-height bounds determine
tableau dimensions depending only on the original input length.
-/

namespace ImpDichotomy.Complexity.NPVerifierTableau

open Turing Computability TM2Micro

variable {verify : Bits × Bits → Bool}

def macroClock (q : Polynomial ℕ) (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (n : ℕ) : ℕ := hverify.time.eval (n + q.eval n + 1)

def microClock (q : Polynomial ℕ) (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (n : ℕ) : ℕ := macroClock q hverify n * overhead hverify.tm

def height (q : Polynomial ℕ) (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (n : ℕ) : ℕ := n + q.eval n + 1 + microClock q hverify n

noncomputable def microClockPolynomial (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : Polynomial ℕ :=
  hverify.time.comp (Polynomial.X+q+1) * Polynomial.C (overhead hverify.tm)

noncomputable def heightPolynomial (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : Polynomial ℕ :=
  Polynomial.X+q+1+microClockPolynomial q hverify

theorem microClock_eq_eval (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (n : ℕ) :
    microClock q hverify n = (microClockPolynomial q hverify).eval n := by
  simp [microClock,macroClock,microClockPolynomial]

theorem height_eq_eval (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (n : ℕ) :
    height q hverify n = (heightPolynomial q hverify).eval n := by
  simp [height,heightPolynomial,microClock_eq_eval]

def physicalInput (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) : List (hverify.tm.Γ hverify.tm.k₀) :=
  (pairEncoding.encode (x,certificate)).map hverify.inputAlphabet.symm

noncomputable def outputs_at_clock (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) (hc : certificate.length ≤ q.eval x.length) :
    TM2OutputsInTime hverify.tm (physicalInput hverify x certificate)
      (some [hverify.outputAlphabet.symm (verify (x,certificate))]) (macroClock q hverify x.length) := by
  have h := hverify.outputsFun (x,certificate)
  have hlen : (pairEncoding.encode (x,certificate)).length ≤ x.length + q.eval x.length + 1 := by
    rw [pairEncoding_length]
    omega
  have htime := MachineComposition.SerialProgram.natPolynomial_eval_monotone hverify.time hlen
  exact {toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans htime}

theorem initial_height_le (tm : FinTM2) (input : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm input).stk k).length ≤ input.length := by
  by_cases hk : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList,hk]

theorem common_height_bound (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) (hc : certificate.length ≤ q.eval x.length) :
    ∀ k, ((initList hverify.tm (physicalInput hverify x certificate)).stk k).length +
      microClock q hverify x.length ≤ height q hverify x.length := by
  intro k
  have h := initial_height_le hverify.tm (physicalInput hverify x certificate) k
  have hlen : (physicalInput hverify x certificate).length ≤ x.length + q.eval x.length + 1 := by
    simp only [physicalInput, List.length_map, pairEncoding_length]
    omega
  exact Nat.add_le_add_right (h.trans hlen) _

def Accepted (q : Polynomial ℕ) (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) : Prop :=
  ∃ P : FiniteTableau hverify.tm (height q hverify x.length) (microClock q hverify x.length),
    (P.unpack hverify.tm).Initial (embed hverify.tm.m (initList hverify.tm (physicalInput hverify x certificate))) ∧
    (P.unpack hverify.tm).WellFormed hverify.tm.m ∧
    (P.unpack hverify.tm).Accepts hverify.tm (hverify.outputAlphabet.symm true)

theorem accepted_iff (q : Polynomial ℕ)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) (hc : certificate.length ≤ q.eval x.length) :
    Accepted q hverify x certificate ↔ verify (x,certificate) = true :=
  exists_accepted_finite_tableau_iff hverify.tm (physicalInput hverify x certificate)
    hverify.outputAlphabet (verify (x,certificate)) (macroClock q hverify x.length) (height q hverify x.length)
    (outputs_at_clock q hverify x certificate hc) (common_height_bound q hverify x certificate hc)

theorem np_language_iff_tableaux (L : DecisionLanguage) (q : Polynomial ℕ)
    (verify : Bits × Bits → Bool) (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (hL : ∀ x, x ∈ L ↔ ∃ certificate : Bits,
      certificate.length ≤ q.eval x.length ∧ verify (x,certificate) = true) (x : Bits) :
    x ∈ L ↔ ∃ certificate : Bits, certificate.length ≤ q.eval x.length ∧ Accepted q hverify x certificate := by
  rw [hL x]
  constructor
  · rintro ⟨certificate,hc,hv⟩
    exact ⟨certificate,hc,(accepted_iff q hverify x certificate hc).mpr hv⟩
  · rintro ⟨certificate,hc,hv⟩
    exact ⟨certificate,hc,(accepted_iff q hverify x certificate hc).mp hv⟩

end ImpDichotomy.Complexity.NPVerifierTableau
