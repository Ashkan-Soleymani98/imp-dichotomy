import ImpDichotomy.Complexity.MachinePolynomialBounds
import ImpDichotomy.Complexity.MachineVerifierInputs
import ImpDichotomy.Complexity.MachineClosure

/-!
# NP and coNP closure under actual polynomial-time many-one reductions

The source certificate bound is composed with a proved machine output-length
bound. The verifier separately enforces the target's original certificate
bound. Without this guard a target verifier could accept extra certificates
outside the range for which its NP specification gives soundness.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace NPClosureMachine

def pairLetter : ProductMachine.Symbol Bool Bool → PairSymbol
  | .left b | .right b => .bit b
  | .separator => .separator

theorem pairLetter_encode (p : Bits × Bits) :
    ((ProductMachine.encoding bitsEncoding bitsEncoding).encode p).map pairLetter =
      pairEncoding.encode p := by
  simp [ProductMachine.encoding, ProductMachine.encode, bitsEncoding, pairEncoding,
    List.map_append, List.map_map, pairLetter, Function.comp_def]

noncomputable def pairComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding bitsEncoding bitsEncoding) pairEncoding id :=
  encodedMapComputableInPolyTime _ _ id pairLetter .separator pairLetter_encode

def verifier (map : Bits → Bits) (bound : Polynomial ℕ)
    (verify : Bits × Bits → Bool) (pair : Bits × Bits) : Bool :=
  PolynomialBoundMachine.certificateWithin bound (map pair.1, pair.2) &&
    verify (map pair.1, pair.2)

theorem verifier_eq_true (map : Bits → Bits) (bound : Polynomial ℕ)
    (verify : Bits × Bits → Bool) (pair : Bits × Bits) :
    verifier map bound verify pair = true ↔
      pair.2.length ≤ bound.eval (map pair.1).length ∧ verify (map pair.1, pair.2) = true := by
  simp only [verifier, Bool.and_eq_true, PolynomialBoundMachine.certificateWithin_eq_true]

noncomputable def verifierComputableInPolyTime (map : Bits → Bits)
    (hmap : TM2ComputableInPolyTime bitsEncoding bitsEncoding map)
    (bound : Polynomial ℕ) (verify : Bits × Bits → Bool)
    (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) :
    TM2ComputableInPolyTime pairEncoding finEncodingBoolBool (verifier map bound verify) := by
  have hx := productFirstTotalComputableInPolyTime bitsEncoding bitsEncoding
  have hc := productSecondTotalComputableInPolyTime bitsEncoding bitsEncoding
  have hm := MachineComposition.comp hx hmap
  have hp := fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hc
  have hg := MachineComposition.comp hp (PolynomialBoundMachine.certificateWithinComputableInPolyTime bound)
  have hv := MachineComposition.comp (MachineComposition.comp hp pairComputableInPolyTime) hverify
  have h := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hv)
    BooleanListMachine.andComputableInPolyTime
  simpa only [Function.comp_def, verifier, Function.comp_id] using
    MachineComposition.comp VerifierInputsMachine.computableInPolyTime h

end NPClosureMachine

/-- The finite program's push bound gives an actual polynomial bound on
output length, without any assumption about the represented function. -/
theorem PolynomialTime.output_length_bound {A B : Type}
    {ea : FinEncoding A} {eb : FinEncoding B} {f : A → B}
    (hf : PolynomialTime ea eb f) :
    ∃ p : Polynomial ℕ, ∀ x,
      (eb.encode (f x)).length ≤ p.eval (ea.encode x).length := by
  obtain ⟨hf⟩ := hf
  refine ⟨Polynomial.X + hf.time * Polynomial.C (MachineComposition.pushBound hf.tm), ?_⟩
  intro x
  have h := MachineComposition.outputsInTime_length hf.tm _ _ _ (hf.outputsFun x)
  simpa only [List.length_map, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] using h

theorem InNP.of_manyOneReduction {L K : DecisionLanguage}
    (r : ManyOneReduction L K) (hK : InNP K) : InNP L := by
  obtain ⟨bound, verify, htime, hcorrect⟩ := hK
  obtain ⟨size, hsize⟩ := r.time.output_length_bound
  obtain ⟨hmap⟩ := r.time
  obtain ⟨hverify⟩ := htime
  refine ⟨bound.comp size, NPClosureMachine.verifier r.map bound verify,
    ⟨NPClosureMachine.verifierComputableInPolyTime r.map hmap bound verify hverify⟩, ?_⟩
  intro x
  have hlen : (r.map x).length ≤ size.eval x.length := hsize x
  constructor
  · intro hx
    obtain ⟨certificate, hcert, hacc⟩ := (hcorrect (r.map x)).mp ((r.correct x).mp hx)
    refine ⟨certificate, ?_, ?_⟩
    · rw [Polynomial.eval_comp]
      exact hcert.trans (SerialProgram.natPolynomial_eval_monotone bound hlen)
    · exact (NPClosureMachine.verifier_eq_true _ _ _ _).mpr ⟨hcert, hacc⟩
  · rintro ⟨certificate, _, hacc⟩
    obtain ⟨hcert, hverify⟩ := (NPClosureMachine.verifier_eq_true _ _ _ _).mp hacc
    exact (r.correct x).mpr ((hcorrect (r.map x)).mpr ⟨certificate, hcert, hverify⟩)

theorem InCoNP.of_manyOneReduction {L K : DecisionLanguage}
    (r : ManyOneReduction L K) (hK : InCoNP K) : InCoNP L :=
  InNP.of_manyOneReduction r.complement hK

theorem NPComplete.of_manyOneReduction {L K : DecisionLanguage}
    (hL : NPComplete L) (r : ManyOneReduction L K) (hK : InNP K) : NPComplete K := by
  refine ⟨hK, ?_⟩
  intro H hH
  obtain ⟨s⟩ := hL.2 H hH
  exact ⟨s.trans r⟩

theorem CoNPComplete.of_manyOneReduction {L K : DecisionLanguage}
    (hL : CoNPComplete L) (r : ManyOneReduction L K) (hK : InCoNP K) : CoNPComplete K := by
  refine ⟨hK, ?_⟩
  intro H hH
  obtain ⟨s⟩ := hL.2 H hH
  exact ⟨s.trans r⟩

end ImpDichotomy.Complexity
