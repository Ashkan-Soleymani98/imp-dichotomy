import ImpDichotomy.Complexity.MachineFanout
import ImpDichotomy.Complexity.MachineIntAdd
import ImpDichotomy.Complexity.MachineIntMultiply
import ImpDichotomy.Complexity.MachinePrepend
import ImpDichotomy.Complexity.DivisionFreeBounds

/-!
# Actual division-free fraction arithmetic machines

Numerators use the explicit sign/absolute-magnitude encoding. Denominators
are positive canonical binary naturals. The two fields, and pairs of whole
fractions, have finite tagged alphabets and explicit separators. All machine
certificates are constructed from the checked scalar programs, projection,
input duplication and serial composition.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace RawFractionMachine

def encode (c : RationalCoefficient) : List (ProductMachine.Symbol Bool Bool) :=
  ProductMachine.encode (IntMagnitudeMachine.encode c.numerator) (encodeNat c.denominator)

def decode (word : List (ProductMachine.Symbol Bool Bool)) : Option RationalCoefficient := do
  let numerator ← IntMagnitudeMachine.decode (word.filterMap ProductMachine.leftLetter)
  let denominatorBits := word.filterMap ProductMachine.rightLetter
  if canonicalNatBits denominatorBits then
    let denominator := decodeNat denominatorBits
    if h : 0 < denominator then some ⟨numerator, denominator, h⟩ else none
  else none

@[simp] theorem decode_encode (c : RationalCoefficient) : decode (encode c) = some c := by
  rcases c with ⟨numerator, denominator, positive⟩
  simp [decode, encode, canonicalNatBits_encode, positive]

def encoding : FinEncoding RationalCoefficient where
  Γ := ProductMachine.Symbol Bool Bool
  encode := encode
  decode := decode
  decode_encode := decode_encode
  ΓFin := inferInstance

def pairEncoding : FinEncoding (RationalCoefficient × RationalCoefficient) :=
  ProductMachine.encoding encoding encoding

def defaultInput : pairEncoding.Γ := ProductMachine.Symbol.separator

def componentsEncoding : FinEncoding (ℤ × ℕ) :=
  ProductMachine.encoding IntMagnitudeMachine.encoding finEncodingNatBool

@[simp] theorem encode_length (c : RationalCoefficient) :
    (encode c).length = c.numerator.natAbs.size + c.denominator.size + 2 := by
  simp [encode, IntMagnitudeMachine.encode, PrefixCodec.encodeNat_length]
  omega

theorem binaryWidth_le_length (c : RationalCoefficient) : c.binaryWidth ≤ (encode c).length := by
  rw [encode_length]
  exact max_le (by omega) (by omega)

theorem length_le_binaryWidth (c : RationalCoefficient) : (encode c).length ≤ 2 * c.binaryWidth + 2 := by
  rw [encode_length]
  have hn : c.numerator.natAbs.size ≤ c.binaryWidth := Nat.le_max_left _ _
  have hd : c.denominator.size ≤ c.binaryWidth := Nat.le_max_right _ _
  omega

theorem rawMul_width (a b : RationalCoefficient) :
    (a.rawMul b).binaryWidth ≤ a.binaryWidth + b.binaryWidth + 1 :=
  (a.fits_binaryWidth.rawMul b.fits_binaryWidth).binaryWidth_le

theorem rawAdd_width (a b : RationalCoefficient) :
    (a.rawAdd b).binaryWidth ≤ a.binaryWidth + b.binaryWidth + 2 := by
  simpa only [Nat.add_assoc] using
    (a.fits_binaryWidth.rawAdd b.fits_binaryWidth).binaryWidth_le

theorem rawMul_length (a b : RationalCoefficient) :
    (encode (a.rawMul b)).length ≤ 2 * ((encode a).length + (encode b).length) + 4 := by
  have hout := length_le_binaryWidth (a.rawMul b)
  have hw := rawMul_width a b
  have ha := binaryWidth_le_length a
  have hb := binaryWidth_le_length b
  omega

theorem rawAdd_length (a b : RationalCoefficient) :
    (encode (a.rawAdd b)).length ≤ 2 * ((encode a).length + (encode b).length) + 6 := by
  have hout := length_le_binaryWidth (a.rawAdd b)
  have hw := rawAdd_width a b
  have ha := binaryWidth_le_length a
  have hb := binaryWidth_le_length b
  omega

theorem crossProduct_size (a b : RationalCoefficient) :
    (a.numerator * (b.denominator : ℤ)).natAbs.size ≤ a.binaryWidth + b.binaryWidth + 1 := by
  have hbound : (a.numerator * (b.denominator : ℤ)).natAbs ≤ 2 ^ (a.binaryWidth + b.binaryWidth) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul a.fits_binaryWidth.1 b.fits_binaryWidth.2
  apply Nat.size_le.mpr
  have hpow : 2 ^ (a.binaryWidth + b.binaryWidth) < 2 ^ (a.binaryWidth + b.binaryWidth + 1) := by
    have hp := Nat.two_pow_pos (a.binaryWidth + b.binaryWidth)
    rw [pow_succ]
    omega
  exact hbound.trans_lt hpow

theorem crossProduct_length (a b : RationalCoefficient) :
    (IntMagnitudeMachine.encode (a.numerator * (b.denominator : ℤ))).length ≤
      (encode a).length + (encode b).length + 2 := by
  have hw := crossProduct_size a b
  have ha := binaryWidth_le_length a
  have hb := binaryWidth_le_length b
  simp only [IntMagnitudeMachine.encode, List.length_cons, PrefixCodec.encodeNat_length]
  omega

theorem denominatorProduct_length (a b : RationalCoefficient) :
    (encodeNat (a.denominator * b.denominator)).length ≤
      (encode a).length + (encode b).length + 1 := by
  have hout : (a.denominator * b.denominator).size ≤ (a.rawMul b).binaryWidth := Nat.le_max_right _ _
  have hw := rawMul_width a b
  have ha := binaryWidth_le_length a
  have hb := binaryWidth_le_length b
  rw [PrefixCodec.encodeNat_length]
  omega

noncomputable def numeratorComputableInPolyTime :
    TM2ComputableInPolyTime encoding IntMagnitudeMachine.encoding RationalCoefficient.numerator :=
  encodedFilterMapComputableInPolyTime _ _ _ ProductMachine.leftLetter false (fun c => by
    exact ProductMachine.left_encode _ _)

noncomputable def denominatorComputableInPolyTime :
    TM2ComputableInPolyTime encoding finEncodingNatBool RationalCoefficient.denominator :=
  encodedFilterMapComputableInPolyTime _ _ _ ProductMachine.rightLetter false (fun c => by
    exact ProductMachine.right_encode _ _)

def scalarPairLetter : ProductMachine.Symbol Bool Bool → PairSymbol
  | .left b | .right b => .bit b
  | .separator => .separator

noncomputable def natPairAdapter :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
      NatAddMachine.pairEncoding (id : ℕ × ℕ → ℕ × ℕ) :=
  encodedMapComputableInPolyTime _ _ _ scalarPairLetter .separator (fun pair => by
    change (ProductMachine.encode (encodeNat pair.1) (encodeNat pair.2)).map scalarPairLetter =
      NatAddMachine.encodePair pair
    simp [ProductMachine.encode, NatAddMachine.encodePair,
      scalarPairLetter, List.map_map, Function.comp_def])

noncomputable def intPairAdapter :
    TM2ComputableInPolyTime (ProductMachine.encoding IntMagnitudeMachine.encoding IntMagnitudeMachine.encoding)
      IntMagnitudeMachine.pairEncoding (id : ℤ × ℤ → ℤ × ℤ) :=
  encodedMapComputableInPolyTime _ _ _ scalarPairLetter .separator (fun pair => by
    change (ProductMachine.encode (IntMagnitudeMachine.encode pair.1)
      (IntMagnitudeMachine.encode pair.2)).map scalarPairLetter = IntMagnitudeMachine.encodePair pair
    simp [ProductMachine.encode, IntMagnitudeMachine.encodePair,
      scalarPairLetter, List.map_map, Function.comp_def])

noncomputable def multiplyNaturals :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
      finEncodingNatBool (fun pair : ℕ × ℕ => pair.1 * pair.2) := by
  simpa only [Function.comp_def, id_eq] using MachineComposition.comp natPairAdapter natMultiplicationComputableInPolyTime

noncomputable def multiplyIntegers :
    TM2ComputableInPolyTime (ProductMachine.encoding IntMagnitudeMachine.encoding IntMagnitudeMachine.encoding)
      IntMagnitudeMachine.encoding (fun pair : ℤ × ℤ => pair.1 * pair.2) := by
  simpa only [Function.comp_def, id_eq] using MachineComposition.comp intPairAdapter intMultiplicationComputableInPolyTime

noncomputable def addIntegers :
    TM2ComputableInPolyTime (ProductMachine.encoding IntMagnitudeMachine.encoding IntMagnitudeMachine.encoding)
      IntMagnitudeMachine.encoding (fun pair : ℤ × ℤ => pair.1 + pair.2) := by
  simpa only [Function.comp_def, id_eq] using MachineComposition.comp intPairAdapter intAdditionComputableInPolyTime

noncomputable def leftNumerator :
    TM2ComputableInPolyTime pairEncoding IntMagnitudeMachine.encoding
      (fun pair : RationalCoefficient × RationalCoefficient => pair.1.numerator) := by
  simpa only [Function.comp_def] using MachineComposition.comp
    (productFirstComputableInPolyTime encoding encoding .separator) numeratorComputableInPolyTime

noncomputable def rightNumerator :
    TM2ComputableInPolyTime pairEncoding IntMagnitudeMachine.encoding
      (fun pair : RationalCoefficient × RationalCoefficient => pair.2.numerator) := by
  simpa only [Function.comp_def] using MachineComposition.comp
    (productSecondComputableInPolyTime encoding encoding .separator) numeratorComputableInPolyTime

noncomputable def leftDenominator :
    TM2ComputableInPolyTime pairEncoding finEncodingNatBool
      (fun pair : RationalCoefficient × RationalCoefficient => pair.1.denominator) := by
  simpa only [Function.comp_def] using MachineComposition.comp
    (productFirstComputableInPolyTime encoding encoding .separator) denominatorComputableInPolyTime

noncomputable def rightDenominator :
    TM2ComputableInPolyTime pairEncoding finEncodingNatBool
      (fun pair : RationalCoefficient × RationalCoefficient => pair.2.denominator) := by
  simpa only [Function.comp_def] using MachineComposition.comp
    (productSecondComputableInPolyTime encoding encoding .separator) denominatorComputableInPolyTime

noncomputable def leftDenominatorInt :
    TM2ComputableInPolyTime pairEncoding IntMagnitudeMachine.encoding
      (fun pair : RationalCoefficient × RationalCoefficient => (pair.1.denominator : ℤ)) := by
  simpa only [Function.comp_def] using MachineComposition.comp leftDenominator natCastIntComputableInPolyTime

noncomputable def rightDenominatorInt :
    TM2ComputableInPolyTime pairEncoding IntMagnitudeMachine.encoding
      (fun pair : RationalCoefficient × RationalCoefficient => (pair.2.denominator : ℤ)) := by
  simpa only [Function.comp_def] using MachineComposition.comp rightDenominator natCastIntComputableInPolyTime

noncomputable def natMulFunctions {X : Type} {eX : FinEncoding X} {f g : X → ℕ}
    (default : eX.Γ) (hf : TM2ComputableInPolyTime eX finEncodingNatBool f)
    (hg : TM2ComputableInPolyTime eX finEncodingNatBool g) :
    TM2ComputableInPolyTime eX finEncodingNatBool (fun x => f x * g x) := by
  simpa only [Function.comp_def] using
    MachineComposition.comp (fanoutComputableInPolyTime default hf hg) multiplyNaturals

noncomputable def intMulFunctions {X : Type} {eX : FinEncoding X} {f g : X → ℤ}
    (default : eX.Γ) (hf : TM2ComputableInPolyTime eX IntMagnitudeMachine.encoding f)
    (hg : TM2ComputableInPolyTime eX IntMagnitudeMachine.encoding g) :
    TM2ComputableInPolyTime eX IntMagnitudeMachine.encoding (fun x => f x * g x) := by
  simpa only [Function.comp_def] using
    MachineComposition.comp (fanoutComputableInPolyTime default hf hg) multiplyIntegers

noncomputable def intAddFunctions {X : Type} {eX : FinEncoding X} {f g : X → ℤ}
    (default : eX.Γ) (hf : TM2ComputableInPolyTime eX IntMagnitudeMachine.encoding f)
    (hg : TM2ComputableInPolyTime eX IntMagnitudeMachine.encoding g) :
    TM2ComputableInPolyTime eX IntMagnitudeMachine.encoding (fun x => f x + g x) := by
  simpa only [Function.comp_def] using
    MachineComposition.comp (fanoutComputableInPolyTime default hf hg) addIntegers

noncomputable def fromComponents {X : Type} {eX : FinEncoding X} (f : X → RationalCoefficient)
    (h : TM2ComputableInPolyTime eX componentsEncoding (fun x => ((f x).numerator, (f x).denominator))) :
    TM2ComputableInPolyTime eX encoding f where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun x := h.outputsFun x

noncomputable def rawMulComputableInPolyTime :
    TM2ComputableInPolyTime pairEncoding encoding
      (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawMul pair.2) := by
  let numerator := intMulFunctions defaultInput leftNumerator rightNumerator
  let denominator := natMulFunctions defaultInput leftDenominator rightDenominator
  exact fromComponents _ (fanoutComputableInPolyTime defaultInput numerator denominator)

noncomputable def rawAddComputableInPolyTime :
    TM2ComputableInPolyTime pairEncoding encoding
      (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawAdd pair.2) := by
  let crossLeft := intMulFunctions defaultInput leftNumerator rightDenominatorInt
  let crossRight := intMulFunctions defaultInput rightNumerator leftDenominatorInt
  let numerator := intAddFunctions defaultInput crossLeft crossRight
  let denominator := natMulFunctions defaultInput leftDenominator rightDenominator
  exact fromComponents _ (fanoutComputableInPolyTime defaultInput numerator denominator)

theorem polynomialTime_rawMul : PolynomialTime pairEncoding encoding
    (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawMul pair.2) :=
  ⟨rawMulComputableInPolyTime⟩

theorem polynomialTime_rawAdd : PolynomialTime pairEncoding encoding
    (fun pair : RationalCoefficient × RationalCoefficient => pair.1.rawAdd pair.2) :=
  ⟨rawAddComputableInPolyTime⟩

end RawFractionMachine
end ImpDichotomy.Complexity
