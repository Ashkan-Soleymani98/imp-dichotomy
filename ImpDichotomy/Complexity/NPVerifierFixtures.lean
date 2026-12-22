import ImpDichotomy.Complexity.NPVerifierRawRecipes
import ImpDichotomy.Complexity.MachineBooleanListEncoding
import ImpDichotomy.Reduction.BooleanNAE

/-! # Kernel-checked edge cases for the actual verifier tableau construction -/

namespace ImpDichotomy.Complexity.NPVerifierFixtures

open Turing Computability
open NPVerifierTableau

private noncomputable def always (b : Bool) :
    TM2ComputableInPolyTime pairEncoding finEncodingBoolBool (fun _ : Bits × Bits => b) :=
  constantEncodedComputableInPolyTime pairEncoding finEncodingBoolBool b

theorem empty_certificate_accepts :
    (numberedInput 0 (always true) []).instance.Solutions.Nonempty := by
  apply (numberedInput_satisfiable_iff 0 (always true) []).mpr
  exact ⟨[],by simp,rfl⟩

theorem no_certificate_rejects (x : Bits) (q : Polynomial ℕ) :
    ¬(numberedInput q (always false) x).instance.Solutions.Nonempty := by
  rw [numberedInput_satisfiable_iff]
  rintro ⟨certificate,_,h⟩
  exact Bool.noConfusion h

theorem actual_binary_accepts_empty :
    encodedCSP 0 (always true) [] ∈ CSPBinary.satisfiabilityLanguage (TableauCSP.language (always true).tm) := by
  exact (encodedCSP_correct 0 (always true) []).mpr ⟨[],by simp,rfl⟩

theorem actual_binary_rejects_empty :
    encodedCSP 0 (always false) [] ∉ CSPBinary.satisfiabilityLanguage (TableauCSP.language (always false).tm) := by
  rw [encodedCSP_correct]
  rintro ⟨certificate,_,h⟩
  exact Bool.noConfusion h

theorem certificate_cannot_resume_after_blank :
    ¬OptionPrefixes.Local [some true,none,some false] := by
  simp [OptionPrefixes.Local]

theorem variable_certificate_prefix :
    OptionPrefixes.word [some true,some false,none,none] = [true,false] := rfl

theorem polynomial_marker_zero :
    (PolynomialMarkerMachine.markers 0 []).length = 0 := by
  rw [PolynomialMarkerMachine.markers_length]
  simp

theorem polynomial_marker_empty_constant :
    (PolynomialMarkerMachine.markers (Polynomial.X^2+3) []).length = 3 := by
  rw [PolynomialMarkerMachine.markers_length]
  simp

theorem consecutive_control : (numbering 2 1 (TableauCSP.stateVar (1 : Fin 2))).val = 1 := rfl
theorem consecutive_column : (numbering 2 1 (TableauCSP.columnVar (1 : Fin 2) (2 : Fin 3))).val = 7 := rfl

/- The auxiliary stack alphabet is infinite. The primitive simulation and
the eventual fixed finite CSP use only its actually reachable letters. -/
private def infiniteStackMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ b := match b with | true => Nat | false => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .push true (fun _ => (37 : ℕ)) .halt

theorem primitive_push :
    (show List ℕ from (TM2Micro.run infiniteStackMachine.m 1
      (TM2Micro.embed infiniteStackMachine.m (initList infiniteStackMachine []))).stk true) = [37] := rfl

theorem primitive_halt :
    (TM2Micro.run infiniteStackMachine.m 2
      (TM2Micro.embed infiniteStackMachine.m (initList infiniteStackMachine []))).l = none := rfl

theorem primitive_padded_push :
    (show List ℕ from (TM2Micro.run infiniteStackMachine.m 5
      (TM2Micro.embed infiniteStackMachine.m (initList infiniteStackMachine []))).stk true) = [37] := rfl

end ImpDichotomy.Complexity.NPVerifierFixtures
