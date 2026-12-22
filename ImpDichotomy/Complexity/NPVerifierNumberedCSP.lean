import ImpDichotomy.Complexity.NPVerifierCSP
import ImpDichotomy.Complexity.CSPInputLanguage
import ImpDichotomy.Complexity.UnboundedInputValidation

/-!
# Consecutively numbered verifier CSP inputs

Every control precedes the row-major stack-column grid. The actual original
binary syntax is used, including explicit declarations and an empty query.
This file proves semantic correctness; the writer machine is separate.
-/

namespace ImpDichotomy.Complexity.NPVerifierTableau

open Turing Computability TM2Micro

def declarations (H T : ℕ) : List Unit := List.replicate ((T+1)*(H+2)) ()

def numbering (H T : ℕ) : TableauCSP.Var H T ≃ Fin (declarations H T).length :=
  ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by simp only [declarations,List.length_replicate]; ring))

@[simp] theorem numbering_state (H T : ℕ) (t : Fin (T+1)) :
    (numbering H T (TableauCSP.stateVar t)).val = t.val := rfl

@[simp] theorem numbering_column (H T : ℕ) (t : Fin (T+1)) (i : Fin (H+1)) :
    (numbering H T (TableauCSP.columnVar t i)).val = (T+1)+t.val*(H+1)+i.val := by
  change (T+1)+(i.val+(H+1)*t.val) = _
  ac_rfl

noncomputable def numberedInput (q : Polynomial ℕ) {verify : Bits × Bits → Bool}
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    Input (TableauCSP.language ht.tm) 0 where
  declarations := declarations (height q ht x.length) (microClock q ht x.length)
  constraints := ((verifierInstance q ht x).renameVariables
    (numbering (height q ht x.length) (microClock q ht x.length))).constraints
  polynomial := ⟨[]⟩

theorem numberedInput_satisfiable_iff (q : Polynomial ℕ) {verify : Bits × Bits → Bool}
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    (numberedInput q ht x).instance.Solutions.Nonempty ↔
      ∃ certificate : Bits, certificate.length ≤ q.eval x.length ∧ verify (x,certificate) = true := by
  rw [← verifierInstance_satisfiable_iff q ht x]
  let e := numbering (height q ht x.length) (microClock q ht x.length)
  change ((verifierInstance q ht x).renameVariables e).Solutions.Nonempty ↔ _
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a ∘ e,((verifierInstance q ht x).mem_solutions_renameVariables e a).mp ha⟩
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ e.symm,?_⟩
    apply ((verifierInstance q ht x).mem_solutions_renameVariables e _).mpr
    convert ha using 1
    ext y
    exact congrArg a (e.symm_apply_apply y)

noncomputable def encodedCSP (q : Polynomial ℕ) {verify : Bits × Bits → Bool}
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) : Bits :=
  (BinaryInput.inputCodec (TableauCSP.language ht.tm) 0).encode (numberedInput q ht x)

theorem encodedCSP_correct (q : Polynomial ℕ) {verify : Bits × Bits → Bool}
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    encodedCSP q ht x ∈ CSPBinary.satisfiabilityLanguage (TableauCSP.language ht.tm) ↔
      ∃ certificate : Bits, certificate.length ≤ q.eval x.length ∧ verify (x,certificate) = true := by
  rw [encodedCSP,CSPBinary.encode_mem_satisfiabilityLanguage,numberedInput_satisfiable_iff]

theorem encodedCSP_raw (q : Polynomial ℕ) {verify : Bits × Bits → Bool}
    (ht : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) (x : Bits) :
    encodedCSP q ht x = BinaryInput.Unbounded.inputCodec.encode
      (BinaryInput.Unbounded.eraseInput (numberedInput q ht x)) :=
  BinaryInput.Unbounded.input_encode_erase _ _ _

end ImpDichotomy.Complexity.NPVerifierTableau
