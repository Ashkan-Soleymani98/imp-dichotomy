import Mathlib.Computability.TMComputable
import Mathlib

/-!
# Machine-based complexity classes

These definitions use Mathlib's actual finite multitape Turing-machine model.
Polynomial time is a machine execution bound in the encoded input length.
No arithmetic-operation model or abstract replacement for P is used.

The incomplete `TM2ComputableInPolyTime.comp` declaration in this Mathlib
version is deliberately not used. The project supplies its own checked
construction in `MachineGeneralComposition.lean` and closure results in
`MachineClosure.lean`.
-/

namespace ImpDichotomy.Complexity

abbrev Bits := List Bool
abbrev DecisionLanguage := Set Bits

def bitsEncoding : Computability.FinEncoding Bits where
  Γ := Bool
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstance

inductive PairSymbol
  | bit : Bool → PairSymbol
  | separator : PairSymbol
  deriving DecidableEq, Fintype

def decodeBitSymbols : List PairSymbol → Option Bits
  | [] => some []
  | PairSymbol.bit b :: rest => List.cons b <$> decodeBitSymbols rest
  | PairSymbol.separator :: _ => none

def decodePairSymbols : List PairSymbol → Option (Bits × Bits)
  | [] => none
  | PairSymbol.separator :: rest => (fun ys => ([], ys)) <$> decodeBitSymbols rest
  | PairSymbol.bit b :: rest => (fun xy => (b :: xy.1, xy.2)) <$> decodePairSymbols rest

@[simp]
theorem decodeBitSymbols_map (xs : Bits) :
    decodeBitSymbols (xs.map PairSymbol.bit) = some xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [decodeBitSymbols, ih]

theorem decodePairSymbols_encode (xs ys : Bits) :
    decodePairSymbols (xs.map PairSymbol.bit ++ PairSymbol.separator ::
      ys.map PairSymbol.bit) = some (xs, ys) := by
  induction xs with
  | nil => simp [decodePairSymbols]
  | cons b xs ih => simp [decodePairSymbols, ih]

def pairEncoding : Computability.FinEncoding (Bits × Bits) where
  Γ := PairSymbol
  encode xy := xy.1.map PairSymbol.bit ++ PairSymbol.separator :: xy.2.map PairSymbol.bit
  decode := decodePairSymbols
  decode_encode xy := decodePairSymbols_encode xy.1 xy.2
  ΓFin := inferInstance

@[simp]
theorem pairEncoding_length (x y : Bits) :
    (pairEncoding.encode (x, y)).length = x.length + y.length + 1 := by
  simp [pairEncoding]
  omega

def PolynomialTime {A B : Type} (ea : Computability.FinEncoding A)
    (eb : Computability.FinEncoding B) (f : A → B) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

def InP (L : DecisionLanguage) : Prop :=
  ∃ decide : Bits → Bool,
    PolynomialTime bitsEncoding Computability.finEncodingBoolBool decide ∧
      ∀ x, decide x = true ↔ x ∈ L

def InNP (L : DecisionLanguage) : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : Bits × Bits → Bool),
    PolynomialTime pairEncoding Computability.finEncodingBoolBool verify ∧
      ∀ x, x ∈ L ↔ ∃ certificate : Bits,
        certificate.length ≤ bound.eval x.length ∧ verify (x, certificate) = true

def InCoNP (L : DecisionLanguage) : Prop := InNP Lᶜ

structure ManyOneReduction (L K : DecisionLanguage) where
  map : Bits → Bits
  time : PolynomialTime bitsEncoding bitsEncoding map
  correct : ∀ x, x ∈ L ↔ map x ∈ K

noncomputable def ManyOneReduction.identity (L : DecisionLanguage) :
    ManyOneReduction L L where
  map := id
  time := ⟨Turing.idComputableInPolyTime bitsEncoding⟩
  correct _ := Iff.rfl

def ManyOneReduction.complement {L K : DecisionLanguage} (r : ManyOneReduction L K) :
    ManyOneReduction Lᶜ Kᶜ where
  map := r.map
  time := r.time
  correct x := not_congr (r.correct x)

def NPComplete (L : DecisionLanguage) : Prop :=
  InNP L ∧ ∀ K : DecisionLanguage, InNP K → Nonempty (ManyOneReduction K L)

def CoNPComplete (L : DecisionLanguage) : Prop :=
  InCoNP L ∧ ∀ K : DecisionLanguage, InCoNP K → Nonempty (ManyOneReduction K L)

/-- Complementing preserves the exact machine-certified reduction map. -/
theorem complement_npComplete {L : DecisionLanguage} (h : NPComplete L) :
    CoNPComplete Lᶜ := by
  constructor
  · simpa only [InCoNP, compl_compl] using h.1
  · intro K hK
    obtain ⟨r⟩ := h.2 Kᶜ hK
    simpa only [compl_compl] using
      (show Nonempty (ManyOneReduction (Kᶜ)ᶜ Lᶜ) from ⟨r.complement⟩)

end ImpDichotomy.Complexity
