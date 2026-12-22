import ImpDichotomy.Complexity.NPVerifierInputProtocol

/-! # Exact initial-row correspondence with bounded actual certificates -/

namespace ImpDichotomy.Complexity.NPVerifierTableau

open Turing Computability TM2Micro
open scoped Classical

variable {verify : Bits × Bits → Bool}

def canonicalColumns (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) (H : ℕ) (i : Fin (H+1)) : PackedColumn hverify.tm :=
  inputColumn hverify.tm (physicalInput hverify x certificate)[i.val]?

theorem columns_eq_canonical (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) (q H : ℕ) (hH : x.length+q+1 ≤ H) (hc : certificate.length ≤ q)
    (column : Fin (H+1) → PackedColumn hverify.tm)
    (hallowed : ∀ i, column i ∈ allowedColumns hverify x q H i)
    (hslots : ∀ j : Fin q, column (certificatePosition x.length q H hH j) = optionBitColumn hverify certificate[j.val]?) :
    column = canonicalColumns hverify x certificate H := by
  funext i
  unfold canonicalColumns
  by_cases hi : i.val < x.length
  · have ha : column i = optionBitColumn hverify (some (x.get ⟨i.val,hi⟩)) := by
      simpa only [allowedColumns,dif_pos hi,Finset.mem_singleton] using hallowed i
    rw [ha,physicalInput_prefix hverify x certificate i.val hi]
    rfl
  · by_cases heq : i.val = x.length
    · have ha : column i = separatorColumn hverify := by
        simpa only [allowedColumns,dif_neg hi,if_pos heq,Finset.mem_singleton] using hallowed i
      rw [ha,heq,physicalInput_separator]
      rfl
    · by_cases hlt : i.val < x.length+q+1
      · let j : Fin q := ⟨i.val-(x.length+1),by omega⟩
        have hj : certificatePosition x.length q H hH j = i := by
          apply Fin.ext
          simp only [certificatePosition,j]
          omega
        rw [← hj,hslots j]
        change optionBitColumn hverify certificate[j.val]? = inputColumn hverify.tm
          (physicalInput hverify x certificate)[x.length+1+j.val]?
        rw [physicalInput_certificate]
        rfl
      · have ha : column i = inputColumn hverify.tm none := by
          simpa only [allowedColumns,dif_neg hi,if_neg heq,if_neg hlt,Finset.mem_singleton] using hallowed i
        have hlen : (physicalInput hverify x certificate).length ≤ i.val := by
          simp only [physicalInput,List.length_map,pairEncoding_length]
          omega
        rw [ha,List.getElem?_eq_none hlen]

theorem canonical_allowed (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) (q H : ℕ) (hc : certificate.length ≤ q) (i : Fin (H+1)) :
    canonicalColumns hverify x certificate H i ∈ allowedColumns hverify x q H i := by
  unfold canonicalColumns
  by_cases hi : i.val < x.length
  · rw [physicalInput_prefix hverify x certificate i.val hi]
    simp only [allowedColumns,dif_pos hi,Finset.mem_singleton]
    rfl
  · by_cases heq : i.val = x.length
    · rw [heq,physicalInput_separator]
      simp only [allowedColumns,dif_neg hi,if_pos heq,Finset.mem_singleton]
      rfl
    · by_cases hlt : i.val < x.length+q+1
      · have hij : i.val = x.length+1+(i.val-(x.length+1)) := by omega
        rw [hij,physicalInput_certificate]
        simp only [allowedColumns,dif_neg hi,if_neg heq,if_pos hlt,mem_certificateAllowed]
        exact ⟨certificate[i.val-(x.length+1)]?,rfl⟩
      · have hlen : (physicalInput hverify x certificate).length ≤ i.val := by
          simp only [physicalInput,List.length_map,pairEncoding_length]
          omega
        rw [List.getElem?_eq_none hlen]
        simp only [allowedColumns,dif_neg hi,if_neg heq,if_neg hlt,Finset.mem_singleton]

theorem canonical_adjacent (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) (q H : ℕ) (hH : x.length+q+1 ≤ H)
    (p : Fin (H+1) × Fin (H+1)) (hp : p ∈ certificatePairs x.length q H hH) :
    ![canonicalColumns hverify x certificate H p.1,canonicalColumns hverify x certificate H p.2] ∈
      certificateAdjacent hverify := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  apply (mem_certificateAdjacent hverify _ _).mpr
  have hleft : canonicalColumns hverify x certificate H ⟨x.length+1+j.val,by have hj := j.isLt; omega⟩ =
      optionBitColumn hverify certificate[j.val]? := by
    unfold canonicalColumns
    rw [physicalInput_certificate]
    rfl
  have hright : canonicalColumns hverify x certificate H ⟨x.length+2+j.val,by have hj := j.isLt; omega⟩ =
      optionBitColumn hverify certificate[j.val+1]? := by
    unfold canonicalColumns
    change inputColumn hverify.tm (physicalInput hverify x certificate)[x.length+2+j.val]? = _
    have heq : x.length+2+j.val = x.length+1+(j.val+1) := by omega
    rw [heq,physicalInput_certificate]
    rfl
  intro hnone
  rw [hleft] at hnone
  have hget : certificate[j.val]? = none := optionBitColumn_injective hverify hnone
  have hlen : certificate.length ≤ j.val := List.getElem?_eq_none_iff.mp hget
  have hnext : certificate[j.val+1]? = none := List.getElem?_eq_none (by omega)
  rw [hright,hnext]
  rfl

def initialControl (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify) : PackedControl hverify.tm :=
  packControl hverify.tm (embed hverify.tm.m (initList hverify.tm [])) (embed_control hverify.tm _)

theorem initial_packing_iff (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x certificate : Bits) {H T : ℕ} (P : FiniteTableau hverify.tm H T) :
    (P.unpack hverify.tm).Initial (embed hverify.tm.m (initList hverify.tm (physicalInput hverify x certificate))) ↔
      P.state 0 = initialControl hverify ∧ P.column 0 = canonicalColumns hverify x certificate H := by
  constructor
  · rintro ⟨hs,hc⟩
    constructor
    · apply unpackControl_injective hverify.tm
      exact hs
    · funext i
      apply unpackColumn_injective hverify.tm
      exact (hc i).trans (initial_cells_inputColumn hverify.tm (physicalInput hverify x certificate) i.val)
  · rintro ⟨hs,hc⟩
    constructor
    · rw [show (P.unpack hverify.tm).state 0 = unpackControl hverify.tm (P.state 0) from rfl,hs]
      rfl
    · intro i
      change unpackColumn hverify.tm (P.column 0 i) = cells (initList hverify.tm (physicalInput hverify x certificate)).stk i.val
      rw [congrFun hc i]
      exact (initial_cells_inputColumn hverify.tm (physicalInput hverify x certificate) i.val).symm

theorem initial_protocol_iff (hverify : TM2ComputableInPolyTime pairEncoding finEncodingBoolBool verify)
    (x : Bits) (q H : ℕ) (hH : x.length+q+1 ≤ H) {T : ℕ} (P : FiniteTableau hverify.tm H T) :
    (P.state 0 = initialControl hverify ∧ (∀ i, P.column 0 i ∈ allowedColumns hverify x q H i) ∧
      ∀ p ∈ certificatePairs x.length q H hH,
        ![P.column 0 p.1,P.column 0 p.2] ∈ certificateAdjacent hverify) ↔
      ∃ certificate : Bits, certificate.length ≤ q ∧
        (P.unpack hverify.tm).Initial (embed hverify.tm.m (initList hverify.tm (physicalInput hverify x certificate))) := by
  constructor
  · rintro ⟨hs,ha,hp⟩
    obtain ⟨certificate,hc,hslots⟩ := extract_certificate hverify x q H hH (P.column 0) ha hp
    exact ⟨certificate,hc,(initial_packing_iff hverify x certificate P).mpr
      ⟨hs,columns_eq_canonical hverify x certificate q H hH hc (P.column 0) ha hslots⟩⟩
  · rintro ⟨certificate,hc,hinit⟩
    obtain ⟨hs,hcol⟩ := (initial_packing_iff hverify x certificate P).mp hinit
    refine ⟨hs,?_,?_⟩
    · intro i
      rw [congrFun hcol i]
      exact canonical_allowed hverify x certificate q H hc i
    · intro p hp
      rw [congrFun hcol p.1,congrFun hcol p.2]
      exact canonical_adjacent hverify x certificate q H hH p hp

end ImpDichotomy.Complexity.NPVerifierTableau
