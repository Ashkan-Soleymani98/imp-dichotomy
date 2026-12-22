import ImpDichotomy.Complexity.MachineFoldEncoding
import ImpDichotomy.Complexity.MachineFiniteFilter
import ImpDichotomy.Complexity.MachineNatSubtract

/-!
# Encodings for dynamic list lookup

The list has one separator per encoded element. The index is a canonical
binary natural. Results use distinct success/failure tags and data letters.
-/

namespace ImpDichotomy.Complexity.ListIndexMachine

open Computability

def encodeOption {A : Type} (eA : FinEncoding A) (result : Option A) :
    List (FiniteFilterMachine.Symbol eA.Γ) :=
  FiniteFilterMachine.encode (eA.encode <$> result)

def decodeOption {A : Type} (eA : FinEncoding A) (word : List (FiniteFilterMachine.Symbol eA.Γ)) :
    Option (Option A) := do
  let result ← FiniteFilterMachine.decode word
  match result with
  | none => some none
  | some encoded => some <$> eA.decode encoded

@[simp] theorem decodeOption_encodeOption {A : Type} (eA : FinEncoding A) (result : Option A) :
    decodeOption eA (encodeOption eA result) = some result := by
  cases result <;> simp [decodeOption, encodeOption, eA.decode_encode]

def optionEncoding {A : Type} (eA : FinEncoding A) : FinEncoding (Option A) where
  Γ := FiniteFilterMachine.Symbol eA.Γ
  encode := encodeOption eA
  decode := decodeOption eA
  decode_encode := decodeOption_encodeOption eA
  ΓFin := by letI := eA.ΓFin; infer_instance

def inputEncoding {A : Type} (eA : FinEncoding A) : FinEncoding (List A × ℕ) :=
  ProductMachine.encoding (FoldMachine.listEncoding eA) finEncodingNatBool

theorem encodeNat_eq_nil_iff (n : ℕ) : encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have hv := congrArg NatSubtractMachine.value h
    simpa [NatSubtractMachine.value] using hv
  · rintro rfl; simp [encodeNat, encodeNum]

theorem predecessor_length (n : ℕ) : (encodeNat n).length ≤ (encodeNat (n + 1)).length := by
  simp only [PrefixCodec.encodeNat_length]
  exact Nat.size_le_size (Nat.le_succ n)

end ImpDichotomy.Complexity.ListIndexMachine
