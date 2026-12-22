import ImpDichotomy.Complexity.Machine

/-!
# Compositional prefix binary codecs

Each parser returns the unconsumed suffix. Natural-number payloads use Mathlib's
binary representation and a linear-overhead framing code, so magnitudes are not
encoded in unary. List framing adds one bit per entry and a terminator.

This file proves codec correctness and representation sizes. It does not claim
that the corresponding Turing-machine implementations or time bounds are proved.
-/

namespace ImpDichotomy.Complexity

structure PrefixCodec (A : Type) where
  encode : A → Bits
  parse : Bits → Option (A × Bits)
  parse_encode : ∀ a rest, parse (encode a ++ rest) = some (a, rest)

namespace PrefixCodec

@[simp]
theorem encode_injective {A : Type} (C : PrefixCodec A) : Function.Injective C.encode := by
  intro a b h
  have ha : C.parse (C.encode a) = some (a, []) := by simpa using C.parse_encode a []
  have hb : C.parse (C.encode b) = some (b, []) := by simpa using C.parse_encode b []
  have hp := congrArg C.parse h
  rw [ha, hb] at hp
  exact congrArg Prod.fst (Option.some.inj hp)

def decode {A : Type} (C : PrefixCodec A) (bits : Bits) : Option A := do
  let (a, rest) ← C.parse bits
  if rest = [] then some a else none

@[simp]
theorem decode_encode {A : Type} (C : PrefixCodec A) (a : A) :
    C.decode (C.encode a) = some a := by
  have h : C.parse (C.encode a) = some (a, []) := by simpa using C.parse_encode a []
  simp [decode, h]

theorem decode_eq_some_iff {A : Type} (C : PrefixCodec A) (input : Bits) (a : A) :
    C.decode input = some a ↔ C.parse input = some (a, []) := by
  cases hp : C.parse input with
  | none => simp [decode, hp]
  | some ar =>
    rcases ar with ⟨b, rest⟩
    by_cases hr : rest = []
    · subst rest; simp [decode, hp]
    · simp [decode, hp, hr]

def toFinEncoding {A : Type} (C : PrefixCodec A) : Computability.FinEncoding A where
  Γ := Bool
  encode := C.encode
  decode := C.decode
  decode_encode := C.decode_encode
  ΓFin := inferInstance

def ofEquiv {A B : Type} (C : PrefixCodec A) (e : A ≃ B) : PrefixCodec B where
  encode b := C.encode (e.symm b)
  parse bits := (fun ar => (e ar.1, ar.2)) <$> C.parse bits
  parse_encode b rest := by simp [C.parse_encode]

theorem ofEquiv_parse_eq_some_iff {A B : Type} (C : PrefixCodec A) (e : A ≃ B)
    (input : Bits) (b : B) (rest : Bits) :
    (C.ofEquiv e).parse input = some (b, rest) ↔
      C.parse input = some (e.symm b, rest) := by
  change (fun ar : A × Bits => (e ar.1, ar.2)) <$> C.parse input = some (b, rest) ↔ _
  cases hp : C.parse input with
  | none => simp
  | some ar =>
    rcases ar with ⟨a, suffix⟩
    change some (e a, suffix) = some (b, rest) ↔
      some (a, suffix) = some (e.symm b, rest)
    rw [Option.some.injEq, Option.some.injEq]
    constructor
    · intro h
      apply Prod.ext
      · simpa using congrArg e.symm (congrArg Prod.fst h)
      · exact congrArg (fun z : B × Bits => z.2) h
    · intro h
      apply Prod.ext
      · simpa using congrArg e (congrArg Prod.fst h)
      · exact congrArg (fun z : A × Bits => z.2) h

def prod {A B : Type} (C : PrefixCodec A) (D : PrefixCodec B) : PrefixCodec (A × B) where
  encode ab := C.encode ab.1 ++ D.encode ab.2
  parse bits := do
    let (a, rest) ← C.parse bits
    let (b, rest') ← D.parse rest
    pure ((a, b), rest')
  parse_encode ab rest := by simp [List.append_assoc, C.parse_encode, D.parse_encode]

@[simp]
theorem prod_length {A B : Type} (C : PrefixCodec A) (D : PrefixCodec B) (ab : A × B) :
    ((C.prod D).encode ab).length = (C.encode ab.1).length + (D.encode ab.2).length := by
  simp [prod]

def sigma {A : Type} {B : A → Type} (C : PrefixCodec A)
    (D : ∀ a, PrefixCodec (B a)) : PrefixCodec (Sigma B) where
  encode ab := C.encode ab.1 ++ (D ab.1).encode ab.2
  parse bits := do
    let (a, rest) ← C.parse bits
    let (b, rest') ← (D a).parse rest
    pure (⟨a, b⟩, rest')
  parse_encode ab rest := by simp [List.append_assoc, C.parse_encode, (D _).parse_encode]

@[simp]
theorem sigma_length {A : Type} {B : A → Type} (C : PrefixCodec A)
    (D : ∀ a, PrefixCodec (B a)) (ab : Sigma B) :
    ((C.sigma D).encode ab).length = (C.encode ab.1).length +
      ((D ab.1).encode ab.2).length := by
  simp [sigma]

theorem sigma_parse_left {A : Type} {B : A → Type} (C : PrefixCodec A)
    (D : ∀ a, PrefixCodec (B a)) (input : Bits) (ab : Sigma B) (rest : Bits)
    (h : (C.sigma D).parse input = some (ab, rest)) :
    ∃ middle, C.parse input = some (ab.1, middle) := by
  cases hp : C.parse input with
  | none => simp [sigma, hp] at h
  | some ar =>
    rcases ar with ⟨a, middle⟩
    cases hd : (D a).parse middle with
    | none => simp [sigma, hp, hd] at h
    | some br =>
      rcases br with ⟨b, suffix⟩
      have heq : ((⟨a, b⟩ : Sigma B), suffix) = (ab, rest) := by
        simpa [sigma, hp, hd] using h
      have hab : (⟨a, b⟩ : Sigma B) = ab := congrArg Prod.fst heq
      refine ⟨middle, ?_⟩
      exact congrArg (fun x => some (x, middle)) (congrArg Sigma.fst hab)

def subtype {A : Type} (C : PrefixCodec A) (p : A → Prop) [DecidablePred p] :
    PrefixCodec {a : A // p a} where
  encode a := C.encode a.val
  parse bits := do
    let (a, rest) ← C.parse bits
    if h : p a then some (⟨a, h⟩, rest) else none
  parse_encode a rest := by simp [C.parse_encode, a.property]

def unit : PrefixCodec Unit where
  encode _ := []
  parse bits := some ((), bits)
  parse_encode a rest := by cases a; rfl

def bool : PrefixCodec Bool where
  encode b := [b]
  parse
    | [] => none
    | b :: rest => some (b, rest)
  parse_encode _ _ := rfl

def frameBits : Bits → Bits
  | [] => [false]
  | b :: rest => true :: b :: frameBits rest

def parseFramedBits : Bits → Option (Bits × Bits)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: [] => none
  | true :: b :: rest => (fun ar => (b :: ar.1, ar.2)) <$> parseFramedBits rest

@[simp]
theorem parseFramedBits_frameBits (bits rest : Bits) :
    parseFramedBits (frameBits bits ++ rest) = some (bits, rest) := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [frameBits, parseFramedBits, ih]

@[simp]
theorem frameBits_length (bits : Bits) : (frameBits bits).length = 2 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [frameBits, ih]; omega

def bits : PrefixCodec Bits where
  encode := frameBits
  parse := parseFramedBits
  parse_encode := parseFramedBits_frameBits

theorem encodePosNum_length (n : PosNum) :
    (Computability.encodePosNum n).length = n.natSize := by
  induction n with
  | one => rfl
  | bit0 n ih => simpa [Computability.encodePosNum, PosNum.natSize] using congrArg Nat.succ ih
  | bit1 n ih => simpa [Computability.encodePosNum, PosNum.natSize] using congrArg Nat.succ ih

theorem encodeNum_length (n : Num) : (Computability.encodeNum n).length = n.natSize := by
  cases n with
  | zero => rfl
  | pos p => exact encodePosNum_length p

theorem encodeNat_length (n : ℕ) : (Computability.encodeNat n).length = Nat.size n := by
  change (Computability.encodeNum (n : Num)).length = Nat.size n
  rw [encodeNum_length, Num.natSize_to_nat]
  simp

def nat : PrefixCodec ℕ where
  encode n := frameBits (Computability.encodeNat n)
  parse input := do
    let (payload, rest) ← parseFramedBits input
    let n := Computability.decodeNat payload
    if Computability.encodeNat n = payload then some (n, rest) else none
  parse_encode n rest := by simp [Computability.decode_encodeNat]

@[simp]
theorem nat_length (n : ℕ) : (nat.encode n).length = 2 * Nat.size n + 1 := by
  simp [nat, encodeNat_length]

/-- Magnitudes below `2^k` have code length at most `2k+1`. -/
theorem nat_length_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) :
    (nat.encode n).length ≤ 2 * k + 1 := by
  rw [nat_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr h)) 1

def int : PrefixCodec ℤ where
  encode
    | .ofNat n => false :: nat.encode n
    | .negSucc n => true :: nat.encode n
  parse
    | [] => none
    | sign :: rest => do
      let (n, tail) ← nat.parse rest
      pure ((if sign then Int.negSucc n else Int.ofNat n), tail)
  parse_encode z rest := by cases z <;> simp [nat.parse_encode]

theorem int_length_le (z : ℤ) : (int.encode z).length ≤ 2 * Nat.size z.natAbs + 2 := by
  cases z with
  | ofNat n => simp [int, nat_length]
  | negSucc n =>
    simp only [int, List.length_cons, nat_length, Int.natAbs_negSucc]
    have h := Nat.size_le_size (Nat.le_succ n)
    omega

def encodeList {A : Type} (C : PrefixCodec A) : List A → Bits
  | [] => [false]
  | a :: rest => true :: (C.encode a ++ encodeList C rest)

def parseListFuel {A : Type} (C : PrefixCodec A) : ℕ → Bits → Option (List A × Bits)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest => do
    let (a, rest') ← C.parse rest
    let (tail, suffix) ← parseListFuel C fuel rest'
    pure (a :: tail, suffix)

theorem parseListFuel_encodeList {A : Type} (C : PrefixCodec A)
    (xs : List A) (rest : Bits) (fuel : ℕ) (h : xs.length + 1 ≤ fuel) :
    parseListFuel C fuel (encodeList C xs ++ rest) = some (xs, rest) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  | cons a xs ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hf : xs.length + 1 ≤ fuel := by simpa using Nat.le_of_succ_le_succ h
      simp [encodeList, parseListFuel, List.append_assoc, C.parse_encode, ih fuel hf]

theorem parseListFuel_length_lt {A : Type} (C : PrefixCodec A)
    (fuel : ℕ) (input : Bits) (xs : List A) (rest : Bits)
    (h : parseListFuel C fuel input = some (xs, rest)) : xs.length < fuel := by
  induction fuel generalizing input xs rest with
  | zero => simp [parseListFuel] at h
  | succ fuel ih =>
    cases input with
    | nil => simp [parseListFuel] at h
    | cons tag input =>
      cases tag with
      | false =>
        have heq : ([], input) = (xs, rest) := by simpa [parseListFuel] using h
        have hx : xs = [] := (congrArg Prod.fst heq).symm
        rw [hx]
        simp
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
            have hx : xs = a :: tail := (congrArg Prod.fst heq).symm
            rw [hx, List.length_cons]
            exact Nat.succ_lt_succ (ih middle tail suffix ht)

theorem encodeList_length {A : Type} (C : PrefixCodec A) (xs : List A) :
    (encodeList C xs).length = xs.length + 1 + (xs.map fun a => (C.encode a).length).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [encodeList, ih]; omega

def list {A : Type} (C : PrefixCodec A) : PrefixCodec (List A) where
  encode := encodeList C
  parse input := parseListFuel C (input.length + 1) input
  parse_encode xs rest := by
    apply parseListFuel_encodeList
    rw [List.length_append, encodeList_length]
    omega

theorem list_parse_length {A : Type} (C : PrefixCodec A) (input : Bits)
    (xs : List A) (rest : Bits) (h : (list C).parse input = some (xs, rest)) :
    xs.length ≤ input.length :=
  Nat.le_of_lt_succ (parseListFuel_length_lt C (input.length + 1) input xs rest h)

@[simp]
theorem list_length {A : Type} (C : PrefixCodec A) (xs : List A) :
    ((list C).encode xs).length = xs.length + 1 +
      (xs.map fun a => (C.encode a).length).sum := encodeList_length C xs

@[simp]
theorem list_unit_length (xs : List Unit) :
    ((list unit).encode xs).length = xs.length + 1 := by
  simp [list_length, unit]

def fin (n : ℕ) : PrefixCodec (Fin n) where
  encode i := nat.encode i.val
  parse input := do
    let (k, rest) ← nat.parse input
    if h : k < n then some (⟨k, h⟩, rest) else none
  parse_encode i rest := by simp [nat.parse_encode, i.isLt]

/-- Finite functions are serialized as lists, with their expected arity checked. -/
def vector {A : Type} (C : PrefixCodec A) (n : ℕ) : PrefixCodec (Fin n → A) where
  encode f := (list C).encode (List.ofFn f)
  parse input := do
    let (xs, rest) ← (list C).parse input
    if h : xs.length = n then
      some ((fun i : Fin n => xs.get ⟨i.val, by simpa only [h] using i.isLt⟩), rest)
    else none
  parse_encode f rest := by
    simp [(list C).parse_encode]

@[simp]
theorem vector_length {A : Type} (C : PrefixCodec A) (n : ℕ) (f : Fin n → A) :
    ((vector C n).encode f).length = n + 1 +
      ((List.ofFn f).map fun a => (C.encode a).length).sum := by
  simp [vector]

end PrefixCodec

end ImpDichotomy.Complexity
