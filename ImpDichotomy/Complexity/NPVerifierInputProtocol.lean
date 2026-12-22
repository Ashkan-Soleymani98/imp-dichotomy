import ImpDichotomy.Complexity.NPVerifierInputColumns

/-!
# Local initial-row protocol for variable-length NP certificates

Input bits and the separator are fixed unary columns. Each certificate
slot contains a bit or blank; adjacent slots forbid a return from blank
to a bit. The extracted certificate is an actual word of length at most
the original NP bound.
-/

namespace ImpDichotomy.Complexity.NPVerifierTableau

open Turing Computability TM2Micro
open scoped Classical

variable {verify : Bits × Bits → Bool}

def separatorColumn (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : PackedColumn hverify.tm :=
  inputColumn hverify.tm (some (hverify.inputAlphabet.symm PairSymbol.separator))

noncomputable def certificateAllowed (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) :
    Finset (PackedColumn hverify.tm) :=
  Finset.univ.filter (fun c => ∃ b : Option Bool, c = optionBitColumn hverify b)

theorem mem_certificateAllowed (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (c : PackedColumn hverify.tm) : c ∈ certificateAllowed hverify ↔ ∃ b : Option Bool, c = optionBitColumn hverify b := by
  simp [certificateAllowed]

noncomputable def certificateAdjacent (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) :
    Finset (Fin 2 → PackedColumn hverify.tm) :=
  Finset.univ.filter (fun c => c 0 = inputColumn hverify.tm none → c 1 = inputColumn hverify.tm none)

theorem mem_certificateAdjacent (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (a b : PackedColumn hverify.tm) : ![a,b] ∈ certificateAdjacent hverify ↔
      (a = inputColumn hverify.tm none → b = inputColumn hverify.tm none) := by
  simp [certificateAdjacent]

noncomputable def allowedColumns (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x : Bits) (q H : ℕ) (i : Fin (H+1)) : Finset (PackedColumn hverify.tm) :=
  if hi : i.val < x.length then {optionBitColumn hverify (some (x.get ⟨i.val,hi⟩))}
  else if i.val = x.length then {separatorColumn hverify}
  else if i.val < x.length + q + 1 then certificateAllowed hverify
  else {inputColumn hverify.tm none}

def certificatePosition (n q H : ℕ) (hH : n+q+1 ≤ H) (j : Fin q) : Fin (H+1) :=
  ⟨n+1+j.val, by have hj := j.isLt; omega⟩

def certificatePairs (n q H : ℕ) (hH : n+q+1 ≤ H) : List (Fin (H+1) × Fin (H+1)) :=
  List.ofFn (fun j : Fin (q-1) =>
    (⟨n+1+j.val, by have hj := j.isLt; omega⟩,⟨n+2+j.val, by have hj := j.isLt; omega⟩))

theorem certificatePair_mem (n q H : ℕ) (hH : n+q+1 ≤ H) (i : ℕ) (hi : i+1 < q) :
    (certificatePosition n q H hH ⟨i,by omega⟩,certificatePosition n q H hH ⟨i+1,hi⟩) ∈
      certificatePairs n q H hH := by
  apply List.mem_ofFn.mpr
  refine ⟨⟨i,by omega⟩,?_⟩
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp only [certificatePosition]
    omega

theorem extract_certificate (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x : Bits) (q H : ℕ) (hH : x.length+q+1 ≤ H)
    (column : Fin (H+1) → PackedColumn hverify.tm)
    (hallowed : ∀ i, column i ∈ allowedColumns hverify x q H i)
    (hpairs : ∀ p ∈ certificatePairs x.length q H hH,
      ![column p.1,column p.2] ∈ certificateAdjacent hverify) :
    ∃ certificate : Bits, certificate.length ≤ q ∧ ∀ j : Fin q,
      column (certificatePosition x.length q H hH j) = optionBitColumn hverify certificate[j.val]? := by
  classical
  have hchoices (j : Fin q) : ∃ b : Option Bool,
      column (certificatePosition x.length q H hH j) = optionBitColumn hverify b := by
    have hi := hallowed (certificatePosition x.length q H hH j)
    have hnot : ¬(certificatePosition x.length q H hH j).val < x.length := by
      simp only [certificatePosition]
      omega
    have hne : (certificatePosition x.length q H hH j).val ≠ x.length := by
      simp only [certificatePosition]
      omega
    have hlt : (certificatePosition x.length q H hH j).val < x.length+q+1 := by
      have hj := j.isLt
      simp only [certificatePosition]
      omega
    simpa only [allowedColumns, dif_neg hnot, if_neg hne, if_pos hlt, mem_certificateAllowed] using hi
  choose values hvalues using hchoices
  have hprefix (i : ℕ) (hi : i+1 < q) : values ⟨i,by omega⟩ = none → values ⟨i+1,hi⟩ = none := by
    intro hnone
    have hp := (mem_certificateAdjacent hverify _ _).mp
      (hpairs _ (certificatePair_mem x.length q H hH i hi))
    have hleft : column (certificatePosition x.length q H hH ⟨i,by omega⟩) = inputColumn hverify.tm none := by
      rw [hvalues,hnone]
      rfl
    have hright := hp hleft
    apply optionBitColumn_injective hverify
    exact (hvalues _).symm.trans hright
  obtain ⟨certificate,hc,hpadding⟩ := OptionPrefixes.ofFn_eq_word_blanks values hprefix
  refine ⟨certificate,hc,?_⟩
  intro j
  rw [hvalues,OptionPrefixes.value_eq_lookup_of_padding values certificate hpadding j]

end ImpDichotomy.Complexity.NPVerifierTableau
