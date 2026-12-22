import ImpDichotomy.Complexity.Codec

/-!
# Successful parsing consumes exactly one canonical code

This supplementary interface records that parsers reject noncanonical codes.
It transports through the codec combinators and provides size bounds on every
successfully decoded bit string, including untrusted inputs.
-/

namespace ImpDichotomy.Complexity.PrefixCodec

def Exact {A : Type} (C : PrefixCodec A) : Prop :=
  ∀ input a rest, C.parse input = some (a, rest) → input = C.encode a ++ rest

theorem Exact.decode {A : Type} {C : PrefixCodec A} (hC : C.Exact)
    (input : Bits) (a : A) (h : C.decode input = some a) : input = C.encode a := by
  simpa using hC input a [] ((decode_eq_some_iff C input a).mp h)

theorem Exact.ofEquiv {A B : Type} {C : PrefixCodec A} (hC : C.Exact) (e : A ≃ B) :
    (C.ofEquiv e).Exact := by
  intro input b rest h
  exact hC input (e.symm b) rest ((ofEquiv_parse_eq_some_iff C e input b rest).mp h)

theorem Exact.prod {A B : Type} {C : PrefixCodec A} {D : PrefixCodec B}
    (hC : C.Exact) (hD : D.Exact) : (C.prod D).Exact := by
  intro input ab rest h
  cases hp : C.parse input with
  | none => simp [PrefixCodec.prod, hp] at h
  | some ar =>
    rcases ar with ⟨a, middle⟩
    cases hd : D.parse middle with
    | none => simp [PrefixCodec.prod, hp, hd] at h
    | some br =>
      rcases br with ⟨b, suffix⟩
      have heq : ((a, b), suffix) = (ab, rest) := by
        simpa [PrefixCodec.prod, hp, hd] using h
      cases heq
      change input = (C.encode a ++ D.encode b) ++ rest
      rw [hC input a middle hp, hD middle b rest hd, List.append_assoc]

theorem Exact.sigma {A : Type} {B : A → Type} {C : PrefixCodec A}
    {D : ∀ a, PrefixCodec (B a)} (hC : C.Exact) (hD : ∀ a, (D a).Exact) :
    (C.sigma D).Exact := by
  intro input ab rest h
  cases hp : C.parse input with
  | none => simp [PrefixCodec.sigma, hp] at h
  | some ar =>
    rcases ar with ⟨a, middle⟩
    cases hd : (D a).parse middle with
    | none => simp [PrefixCodec.sigma, hp, hd] at h
    | some br =>
      rcases br with ⟨b, suffix⟩
      have heq : ((⟨a, b⟩ : Sigma B), suffix) = (ab, rest) := by
        simpa [PrefixCodec.sigma, hp, hd] using h
      cases heq
      change input = (C.encode a ++ (D a).encode b) ++ rest
      rw [hC input a middle hp, hD a middle b rest hd, List.append_assoc]

theorem Exact.subtype {A : Type} {C : PrefixCodec A} (hC : C.Exact)
    (p : A → Prop) [DecidablePred p] : (C.subtype p).Exact := by
  intro input a rest h
  cases hp : C.parse input with
  | none => simp [PrefixCodec.subtype, hp] at h
  | some br =>
    rcases br with ⟨b, suffix⟩
    by_cases hb : p b
    · have heq : ((⟨b, hb⟩ : Subtype p), suffix) = (a, rest) := by
        simpa [PrefixCodec.subtype, hp, hb] using h
      cases heq
      exact hC input b rest hp
    · simp [PrefixCodec.subtype, hp, hb] at h

theorem unit_exact : PrefixCodec.unit.Exact := by
  intro input a rest h
  have hr : input = rest := congrArg Prod.snd (Option.some.inj h)
  exact hr

theorem bool_exact : PrefixCodec.bool.Exact := by
  intro input a rest h
  cases input with
  | nil => simp [PrefixCodec.bool] at h
  | cons b tail =>
    have heq : (b, tail) = (a, rest) := Option.some.inj h
    cases heq
    rfl

theorem parseFramedBits_sound (input payload rest : Bits)
    (h : parseFramedBits input = some (payload, rest)) :
    input = frameBits payload ++ rest := by
  cases input with
  | nil => simp [parseFramedBits] at h
  | cons tag input =>
    cases tag with
    | false =>
      have heq : ([], input) = (payload, rest) := by simpa [parseFramedBits] using h
      cases heq
      rfl
    | true =>
      cases input with
      | nil => simp [parseFramedBits] at h
      | cons b tail =>
        cases hp : parseFramedBits tail with
        | none => simp [parseFramedBits, hp] at h
        | some pr =>
          rcases pr with ⟨bits, suffix⟩
          have heq : (b :: bits, suffix) = (payload, rest) := by
            simpa [parseFramedBits, hp] using h
          cases heq
          have ht := parseFramedBits_sound tail bits rest hp
          simpa [frameBits] using congrArg (fun xs => true :: b :: xs) ht
termination_by input.length

theorem bits_exact : PrefixCodec.bits.Exact := parseFramedBits_sound

theorem nat_exact : PrefixCodec.nat.Exact := by
  intro input n rest h
  cases hp : parseFramedBits input with
  | none => simp [PrefixCodec.nat, hp] at h
  | some pr =>
    rcases pr with ⟨payload, suffix⟩
    by_cases hn : Computability.encodeNat (Computability.decodeNat payload) = payload
    · have heq : (Computability.decodeNat payload, suffix) = (n, rest) := by
        simpa [PrefixCodec.nat, hp, hn] using h
      cases heq
      change input = frameBits (Computability.encodeNat (Computability.decodeNat payload)) ++ rest
      rw [hn]
      exact parseFramedBits_sound input payload rest hp
    · simp [PrefixCodec.nat, hp, hn] at h

theorem int_exact : PrefixCodec.int.Exact := by
  intro input z rest h
  cases input with
  | nil => simp [PrefixCodec.int] at h
  | cons sign input =>
    cases hp : PrefixCodec.nat.parse input with
    | none => simp [PrefixCodec.int, hp] at h
    | some nr =>
      rcases nr with ⟨n, suffix⟩
      cases sign with
      | false =>
        have heq : (Int.ofNat n, suffix) = (z, rest) := by
          simpa [PrefixCodec.int, hp] using h
        cases heq
        simpa [PrefixCodec.int] using congrArg (List.cons false)
          (nat_exact input n rest hp)
      | true =>
        have heq : (Int.negSucc n, suffix) = (z, rest) := by
          simpa [PrefixCodec.int, hp] using h
        cases heq
        simpa [PrefixCodec.int] using congrArg (List.cons true)
          (nat_exact input n rest hp)

theorem parseListFuel_sound {A : Type} {C : PrefixCodec A} (hC : C.Exact)
    (fuel : ℕ) (input : Bits) (xs : List A) (rest : Bits)
    (h : parseListFuel C fuel input = some (xs, rest)) :
    input = encodeList C xs ++ rest := by
  induction fuel generalizing input xs rest with
  | zero => simp [parseListFuel] at h
  | succ fuel ih =>
    cases input with
    | nil => simp [parseListFuel] at h
    | cons tag input =>
      cases tag with
      | false =>
        have heq : ([], input) = (xs, rest) := by simpa [parseListFuel] using h
        cases heq
        rfl
      | true =>
        cases hp : C.parse input with
        | none => simp [parseListFuel, hp] at h
        | some ar =>
          rcases ar with ⟨a, middle⟩
          cases ht : parseListFuel C fuel middle with
          | none => simp [parseListFuel, hp, ht] at h
          | some tr =>
            rcases tr with ⟨tail, suffix⟩
            have heq : (a :: tail, suffix) = (xs, rest) := by
              simpa [parseListFuel, hp, ht] using h
            cases heq
            rw [hC input a middle hp, ih middle tail rest ht]
            simp [encodeList, List.append_assoc]

theorem Exact.list {A : Type} {C : PrefixCodec A} (hC : C.Exact) :
    (PrefixCodec.list C).Exact := by
  intro input xs rest h
  exact parseListFuel_sound hC (input.length + 1) input xs rest h

theorem fin_exact (n : ℕ) : (PrefixCodec.fin n).Exact := by
  intro input a rest h
  cases hp : PrefixCodec.nat.parse input with
  | none => simp [PrefixCodec.fin, hp] at h
  | some kr =>
    rcases kr with ⟨k, suffix⟩
    by_cases hk : k < n
    · have heq : ((⟨k, hk⟩ : Fin n), suffix) = (a, rest) := by
        simpa [PrefixCodec.fin, hp, hk] using h
      cases heq
      exact nat_exact input k rest hp
    · simp [PrefixCodec.fin, hp, hk] at h

theorem Exact.vector {A : Type} {C : PrefixCodec A} (hC : C.Exact) (n : ℕ) :
    (PrefixCodec.vector C n).Exact := by
  intro input f rest h
  cases hp : (PrefixCodec.list C).parse input with
  | none => simp [PrefixCodec.vector, hp] at h
  | some xr =>
    rcases xr with ⟨xs, suffix⟩
    by_cases hn : xs.length = n
    · subst n
      have heq : ((fun i : Fin xs.length => xs.get i), suffix) = (f, rest) := by
        simpa [PrefixCodec.vector, hp] using h
      cases heq
      simpa [PrefixCodec.vector, List.ofFn_get] using hC.list input xs rest hp
    · simp [PrefixCodec.vector, hp, hn] at h

end ImpDichotomy.Complexity.PrefixCodec
