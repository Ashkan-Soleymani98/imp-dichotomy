import ImpDichotomy.Complexity.MachineFiniteValueLookup
import ImpDichotomy.Complexity.MachineNumberedPins

/-! # Actual decoding of fixed, explicitly numbered singleton names -/

namespace ImpDichotomy.Complexity.ConstantTagMachine

open Turing Computability

variable {D : Type} [Fintype D] {b : ℕ}

def table (offset : ℕ) (values : Fin b → D) : List (Bits × D) :=
  (List.finRange b).map (fun i => (finEncodingNatBool.encode (offset + i.val), values i))

def lookup (offset : ℕ) (values : Fin b → D) (name : ℕ) : Option D :=
  FiniteValueLookupMachine.lookup (table offset values) (finEncodingNatBool.encode name)

noncomputable def computableInPolyTime (offset : ℕ) (values : Fin b → D) :
    TM2ComputableInPolyTime finEncodingNatBool (singletonEncoding (Option D)) (lookup offset values) := by
  let h := FiniteValueLookupMachine.computableInPolyTime (table offset values)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun name := h.outputsFun (finEncodingNatBool.encode name)
  }

theorem lookup_tag (offset : ℕ) (values : Fin b → D) (i : Fin b) :
    lookup offset values (offset + i.val) = some (values i) := by
  apply FiniteValueLookupMachine.lookup_of_unique
  · exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  · intro a ha
    obtain ⟨j, _, hj⟩ := List.mem_map.mp ha
    have hnames := finEncodingNatBool.toEncoding.encode_injective (congrArg Prod.fst hj)
    have hji : j = i := Fin.ext (Nat.add_left_cancel hnames)
    subst j
    exact (congrArg Prod.snd hj).symm

theorem lookup_sound (offset : ℕ) (values : Fin b → D) (name : ℕ) (a : D)
    (h : lookup offset values name = some a) : ∃ i : Fin b, name = offset + i.val ∧ a = values i := by
  have hm := FiniteValueLookupMachine.lookup_sound (table offset values) (finEncodingNatBool.encode name) a h
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  exact ⟨i, (finEncodingNatBool.toEncoding.encode_injective (congrArg Prod.fst hi)).symm,
    (congrArg Prod.snd hi).symm⟩

theorem lookup_original (offset : ℕ) (values : Fin b → D) (name : ℕ) (hname : name < offset) :
    lookup offset values name = none := by
  cases hl : lookup offset values name with
  | none => rfl
  | some a =>
    obtain ⟨i, hi, _⟩ := lookup_sound offset values name a hl
    omega

end ImpDichotomy.Complexity.ConstantTagMachine
