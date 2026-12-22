import ImpDichotomy.Complexity.MachineListIndexEncoding
import ImpDichotomy.Complexity.CodecExact

/-!
# A uniform finite encoding of prefix-parser results

Failure/success tags surround a tagged value word, one explicit separator,
and the unchanged bit suffix. List parser values use the checked delimited
list encoding, so empty element words still have an element separator.
-/

namespace ImpDichotomy.Complexity.PrefixParserMachine

open Computability

abbrev ResultSymbol (A : Type) := FiniteFilterMachine.Symbol (ProductMachine.Symbol A Bool)

def resultEncoding {A : Type} (eA : FinEncoding A) : FinEncoding (Option (A × Bits)) :=
  ListIndexMachine.optionEncoding (ProductMachine.encoding eA bitsEncoding)

def encodeResult {A : Type} (eA : FinEncoding A) (result : Option (A × Bits)) : List (ResultSymbol eA.Γ) :=
  (resultEncoding eA).encode result

@[simp] theorem encodeResult_none {A : Type} (eA : FinEncoding A) :
    encodeResult eA none = [.failure] := rfl

@[simp] theorem encodeResult_some {A : Type} (eA : FinEncoding A) (a : A) (suffix : Bits) :
    encodeResult eA (some (a, suffix)) =
      .success :: (eA.encode a).map (fun x => .letter (.left x)) ++
        .letter .separator :: suffix.map (fun b => .letter (.right b)) := by
  simp [encodeResult, resultEncoding, ListIndexMachine.optionEncoding, ListIndexMachine.encodeOption,
    ProductMachine.encoding, ProductMachine.encode, bitsEncoding, FiniteFilterMachine.encode,
    List.map_map, Function.comp_def]

@[simp] theorem encodeResult_some_length {A : Type} (eA : FinEncoding A) (a : A) (suffix : Bits) :
    (encodeResult eA (some (a, suffix))).length = (eA.encode a).length + suffix.length + 2 := by
  simp [encodeResult_some]
  omega

def isSuccess {A : Type} : Option (ResultSymbol A) → Bool
  | some .success => true
  | _ => false

def isElement {A : Type} : Option (ResultSymbol A) → Bool
  | some (.letter (.left _)) => true
  | _ => false

def elementLetter {A : Type} : Option (ResultSymbol A) → FoldMachine.ListSymbol A
  | some (.letter (.left a)) => .data a
  | _ => .separator

def frameToken {A : Type} : FoldMachine.ListSymbol A → ResultSymbol A
  | .data a => .letter (.left a)
  | .separator => .letter .separator

@[simp] theorem elementLetter_frameToken {A : Type} (letter : FoldMachine.ListSymbol A) :
    elementLetter (some (frameToken letter)) = letter := by cases letter <;> rfl

def suffixBit {A : Type} : Option (ResultSymbol A) → Option Bool
  | some (.letter (.right b)) => some b
  | _ => none

theorem suffix_length_le_of_exact {A : Type} {C : PrefixCodec A} (hC : C.Exact)
    (input : Bits) (a : A) (suffix : Bits) (h : C.parse input = some (a, suffix)) :
    suffix.length ≤ input.length := by
  rw [hC input a suffix h, List.length_append]
  omega

end ImpDichotomy.Complexity.PrefixParserMachine
