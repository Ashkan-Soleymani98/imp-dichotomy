import ImpDichotomy.Complexity.CodecExact

/-!
# Exact parsing followed by a checked data validation

Two exact prefix codecs with the same canonical words on valid values agree
on all inputs once the larger syntax is validated. This includes malformed
inputs and arbitrary retained suffixes; it is not only a roundtrip theorem.
-/

namespace ImpDichotomy.Complexity.PrefixCodec

def validatedParse {A B : Type} (raw : PrefixCodec B) (validate : B → Option A)
    (input : Bits) : Option (A × Bits) := do
  let (b, suffix) ← raw.parse input
  let a ← validate b
  pure (a, suffix)

theorem parse_eq_validatedParse {A B : Type} (typed : PrefixCodec A) (raw : PrefixCodec B)
    (htyped : typed.Exact) (hraw : raw.Exact) (erase : A → B) (validate : B → Option A)
    (hencode : ∀ a, typed.encode a = raw.encode (erase a))
    (hround : ∀ a, validate (erase a) = some a)
    (hsound : ∀ b a, validate b = some a → erase a = b) (input : Bits) :
    typed.parse input = validatedParse raw validate input := by
  cases hp : typed.parse input with
  | some result =>
    rcases result with ⟨a, suffix⟩
    have hin := htyped input a suffix hp
    have hr : raw.parse input = some (erase a, suffix) := by
      rw [hin, hencode a]
      exact raw.parse_encode _ _
    simp [validatedParse, hr, hround]
  | none =>
    cases hr : raw.parse input with
    | none => simp [validatedParse, hr]
    | some result =>
      rcases result with ⟨b, suffix⟩
      cases hv : validate b with
      | none => simp [validatedParse, hr, hv]
      | some a =>
        have he := hsound b a hv
        have hin := hraw input b suffix hr
        rw [← he, ← hencode a] at hin
        have hparse : typed.parse input = some (a, suffix) := by
          rw [hin]
          exact typed.parse_encode _ _
        rw [hp] at hparse
        contradiction

theorem encodeList_map {A B : Type} (typed : PrefixCodec A) (raw : PrefixCodec B)
    (erase : A → B) (hencode : ∀ a, typed.encode a = raw.encode (erase a)) (xs : List A) :
    encodeList typed xs = encodeList raw (xs.map erase) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [encodeList, List.map_cons, hencode, ih]

end ImpDichotomy.Complexity.PrefixCodec
