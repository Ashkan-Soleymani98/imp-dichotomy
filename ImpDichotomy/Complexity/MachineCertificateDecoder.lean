import ImpDichotomy.Complexity.CertificateChunkCorrectness
import ImpDichotomy.Complexity.MachineCertificateListEncoding
import ImpDichotomy.Complexity.MachineOptionMap

/-! # An actual polynomial-time decoder for one-hot certificates

The fixed chunk width and enumeration are program parameters. The scanner
holds only an explicitly enumerated partial-chunk state, never a variable
declaration count. Every incomplete or invalid chunk rejects and discards
provisional output. A checked recoder gives the verifier's delimited list
encoding, including for the empty domain.
-/

namespace ImpDichotomy.Complexity.CertificateChunkMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] {k : ℕ} (enumeration : D ≃ Fin k)

def outputEncoding : FinEncoding (Option (List D)) :=
  ListIndexMachine.optionEncoding (FoldMachine.listEncoding (singletonEncoding D))

theorem encodeOption_word (result : Option (List D)) :
    ListIndexMachine.encodeOption (listEncoding D) result = FiniteFilterMachine.encode result := by
  cases result <;> rfl

noncomputable def rawComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (ListIndexMachine.optionEncoding (listEncoding D))
      (decode enumeration) where
  tm := FiniteFilterMachine.computer (filter enumeration)
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun bits := by
    have h := FiniteFilterMachine.computer_outputs (filter enumeration) bits
    change TM2OutputsInTime (FiniteFilterMachine.computer (filter enumeration)) (bits.map id)
      (some ((ListIndexMachine.encodeOption (listEncoding D) (decode enumeration bits)).map id)) _
    simpa only [List.map_id, encodeOption_word, decode, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X] using h

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding (outputEncoding (D := D)) (decode enumeration) := by
  let hrecode := optionMapComputableInPolyTime (listEncoding D) (FoldMachine.listEncoding (singletonEncoding D))
    id [] CertificateListMachine.computableInPolyTime
  have hidentity : Option.map (id : List D → List D) = id := by
    funext result
    cases result <;> rfl
  have hrecode' : TM2ComputableInPolyTime (ListIndexMachine.optionEncoding (listEncoding D))
      (outputEncoding (D := D)) id := by
    simpa only [hidentity] using hrecode
  simpa only [Function.id_comp] using MachineComposition.comp (rawComputableInPolyTime enumeration) hrecode'

theorem polynomialTime : PolynomialTime bitsEncoding (outputEncoding (D := D)) (decode enumeration) :=
  ⟨computableInPolyTime enumeration⟩

end ImpDichotomy.Complexity.CertificateChunkMachine
