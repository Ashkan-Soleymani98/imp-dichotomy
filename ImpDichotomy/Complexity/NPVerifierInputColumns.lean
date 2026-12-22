import ImpDichotomy.Complexity.NPVerifierTableauBounds
import ImpDichotomy.Complexity.MachineTableauConstraints
import ImpDichotomy.Complexity.MachineOptionPrefixes

/-! # Literal input columns and blank sentinels of verifier tableaux -/

namespace ImpDichotomy.Complexity.NPVerifierTableau

open Turing TM2Micro

def inputColumn (tm : FinTM2) (a : Option (tm.Γ tm.k₀)) : PackedColumn tm :=
  packColumn tm (initList tm a.toList).stk (FiniteReachableAlphabet.init_legal tm a.toList) 0

theorem inputColumn_at_input (tm : FinTM2) (a : Option (tm.Γ tm.k₀)) :
    unpackColumn tm (inputColumn tm a) tm.k₀ = a := by
  rw [inputColumn,unpack_packColumn]
  simp only [cells,initList,if_pos rfl]
  cases a <;> rfl

theorem inputColumn_at_other (tm : FinTM2) (a : Option (tm.Γ tm.k₀)) (k : tm.K) (hk : k ≠ tm.k₀) :
    unpackColumn tm (inputColumn tm a) k = none := by
  rw [inputColumn,unpack_packColumn]
  simp [cells,initList,hk]

theorem inputColumn_injective (tm : FinTM2) : Function.Injective (inputColumn tm) := by
  intro a b h
  have heq := congrArg (fun c : PackedColumn tm => unpackColumn tm c tm.k₀) h
  simpa only [inputColumn_at_input] using heq

theorem inputColumn_none (tm : FinTM2) : unpackColumn tm (inputColumn tm none) = fun _ => none := by
  funext k
  by_cases hk : k = tm.k₀
  · subst k
    exact inputColumn_at_input tm none
  · exact inputColumn_at_other tm none k hk

theorem initial_cells_inputColumn (tm : FinTM2) (input : List (tm.Γ tm.k₀)) (i : ℕ) :
    cells (initList tm input).stk i = unpackColumn tm (inputColumn tm input[i]?) := by
  funext k
  by_cases hk : k = tm.k₀
  · subst k
    rw [inputColumn_at_input]
    simp [cells,initList]
  · rw [inputColumn_at_other tm _ k hk]
    simp [cells,initList,hk]

variable {verify : Bits × Bits → Bool}

def optionBitColumn (hverify : Turing.TM2ComputableInPolyTime pairEncoding Computability.finEncodingBoolBool verify)
    (b : Option Bool) : PackedColumn hverify.tm :=
  inputColumn hverify.tm (b.map (fun bit => hverify.inputAlphabet.symm (PairSymbol.bit bit)))

theorem optionBitColumn_injective
    (hverify : Turing.TM2ComputableInPolyTime pairEncoding Computability.finEncodingBoolBool verify) :
    Function.Injective (optionBitColumn hverify) := by
  apply (inputColumn_injective hverify.tm).comp
  apply Option.map_injective
  intro a b h
  exact PairSymbol.bit.inj (hverify.inputAlphabet.symm.injective h)

@[simp] theorem optionBitColumn_none
    (hverify : Turing.TM2ComputableInPolyTime pairEncoding Computability.finEncodingBoolBool verify) :
    optionBitColumn hverify none = inputColumn hverify.tm none := rfl

theorem physicalInput_word
    (hverify : Turing.TM2ComputableInPolyTime pairEncoding Computability.finEncodingBoolBool verify)
    (x certificate : Bits) : physicalInput hverify x certificate =
      x.map (fun b => hverify.inputAlphabet.symm (PairSymbol.bit b)) ++
        hverify.inputAlphabet.symm PairSymbol.separator ::
          certificate.map (fun b => hverify.inputAlphabet.symm (PairSymbol.bit b)) := by
  simp [physicalInput,pairEncoding,List.map_append,List.map_map,Function.comp_def]

theorem physicalInput_prefix
    (hverify : Turing.TM2ComputableInPolyTime pairEncoding Computability.finEncodingBoolBool verify)
    (x certificate : Bits) (i : ℕ) (hi : i < x.length) :
    (physicalInput hverify x certificate)[i]? =
      some (hverify.inputAlphabet.symm (PairSymbol.bit (x.get ⟨i,hi⟩))) := by
  rw [physicalInput_word]
  simp [List.getElem?_append,hi,List.get_eq_getElem]

theorem physicalInput_separator
    (hverify : Turing.TM2ComputableInPolyTime pairEncoding Computability.finEncodingBoolBool verify)
    (x certificate : Bits) :
    (physicalInput hverify x certificate)[x.length]? = some (hverify.inputAlphabet.symm PairSymbol.separator) := by
  rw [physicalInput_word]
  simp [List.getElem?_append]

theorem physicalInput_certificate
    (hverify : Turing.TM2ComputableInPolyTime pairEncoding Computability.finEncodingBoolBool verify)
    (x certificate : Bits) (j : ℕ) :
    (physicalInput hverify x certificate)[x.length+1+j]? =
      certificate[j]?.map (fun b => hverify.inputAlphabet.symm (PairSymbol.bit b)) := by
  rw [physicalInput_word]
  simp only [List.getElem?_append,List.length_map]
  rw [if_neg (show ¬x.length+1+j < x.length by omega)]
  have hsub : x.length+1+j-x.length = j+1 := by omega
  rw [hsub,List.getElem?_cons_succ,List.getElem?_map]

end ImpDichotomy.Complexity.NPVerifierTableau
