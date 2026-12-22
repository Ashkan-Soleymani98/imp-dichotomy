import ImpDichotomy.Complexity.MachineFilterReencode

/-! # Reencoding the verifier's external pair of bit strings

A finite phase bit distinguishes symbols before and after the unique pair
separator. An actual finite filter and checked word unwrap implement the
adapter; both bit strings may be empty.
-/

namespace ImpDichotomy.Complexity.VerifierInputsMachine

open Turing Computability

def bitLetter (right : Bool) (bit : Bool) : ProductMachine.Symbol Bool Bool :=
  if right then .right bit else .left bit

@[simp] theorem bitLetter_false : bitLetter false = ProductMachine.Symbol.left := rfl
@[simp] theorem bitLetter_true : bitLetter true = ProductMachine.Symbol.right := rfl

def filter : FiniteFilter PairSymbol (ProductMachine.Symbol Bool Bool) Bool where
  start := false
  step state token := match token with
    | .bit bit => (state, some (bitLetter state bit))
    | .separator => (true, some .separator)
  accept _ := true

theorem from_bits (state : Bool) (bits : Bits) (rest : List PairSymbol) :
    filter.runFrom state (bits.map .bit ++ rest) =
      (fun word => bits.map (bitLetter state) ++ word) <$> filter.runFrom state rest := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    rw [List.map_cons, List.cons_append, FiniteFilter.runFrom_cons]
    change (fun word => bitLetter state bit :: word) <$>
      filter.runFrom state (bits.map .bit ++ rest) = _
    rw [ih]
    rfl

theorem from_separator (state : Bool) (rest : List PairSymbol) :
    filter.runFrom state (.separator :: rest) =
      (fun word => .separator :: word) <$> filter.runFrom true rest := by
  rw [FiniteFilter.runFrom_cons]
  rfl

theorem from_bits_nil (state : Bool) (bits : Bits) :
    filter.runFrom state (bits.map .bit) = some (bits.map (bitLetter state)) := by
  have h := from_bits state bits []
  simpa [FiniteFilter.runFrom, FiniteFilter.scan, filter] using h

theorem run_encode (pair : Bits × Bits) :
    filter.run (pairEncoding.encode pair) =
      some ((ProductMachine.encoding bitsEncoding bitsEncoding).encode pair) := by
  rcases pair with ⟨left, right⟩
  change filter.runFrom false (left.map .bit ++ .separator :: right.map .bit) =
    some (ProductMachine.encode left right)
  rw [from_bits, from_separator, from_bits_nil]
  simp only [bitLetter_false, bitLetter_true, ProductMachine.encode]
  rfl

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime pairEncoding (ProductMachine.encoding bitsEncoding bitsEncoding) id :=
  encodedFiniteFilterComputableInPolyTime _ _ id filter run_encode

end ImpDichotomy.Complexity.VerifierInputsMachine
