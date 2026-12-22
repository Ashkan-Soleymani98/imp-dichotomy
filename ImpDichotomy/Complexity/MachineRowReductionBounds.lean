import ImpDichotomy.Complexity.BinaryRowReductionInvariant

/-! # Original-minor bit bounds for every reachable outer reducer state -/

namespace ImpDichotomy.Complexity.RowReductionMachine

open Turing Computability
open LinearAlgebra RationalRowMachine

def entryBits (N : ℕ) : ℕ := eliminationEntryBits N N N

def basisItemLength (N : ℕ) : ℕ := N+N*(entryBits N+1)+1

def prefixLength (N : ℕ) : ℕ := 2*N+N*(basisItemLength N+1)+1

theorem entryBits_mono {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    eliminationEntryBits m n N ≤ entryBits N := by
  unfold entryBits eliminationEntryBits
  gcongr

theorem columns_encoded_length (n : ℕ) :
    (columnsEncoding.encode (List.replicate n ())).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FoldMachine.encodeList (singletonEncoding Unit) (() :: List.replicate n ())).length = _
    rw [FoldMachine.encodeList_cons]
    simp only [List.length_append, List.length_map, List.length_cons]
    change 1+((columnsEncoding.encode (List.replicate n ())).length+1) = _
    rw [ih]
    omega

theorem represented_encoded_length (state : State) (N count : ℕ)
    (hrep : Represented state N count) (hcount : count ≤ N) :
    (stateEncoding.encode state).length ≤ prefixLength N := by
  obtain ⟨n, rows, hcols, hbasis, hn, hm, hnum, hden⟩ := hrep
  have hmN := hm.trans hcount
  have hentry := entryBits_mono hmN hn
  have hpivot (b : PivotRow n) (hb : b ∈ rowReduce rows) :
      (RowInsertionMachine.pivotEncoding.encode (RowInsertionMachine.canonicalPivot b)).length ≤ basisItemLength N := by
    have heach (j : Fin n) : (RawFractionMachine.encode (RationalCoefficient.ofRat (b.row j))).length ≤ entryBits N :=
      (rowReduce_entry_canonical_length rows N hnum hden b hb j).trans hentry
    have hrow := canonicalRow_encoded_length_le b.row (entryBits N) heach
    have hi : b.pivot.val.size ≤ N :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (b.pivot.isLt.le.trans hn)
    have hmul := Nat.mul_le_mul_right (entryBits N+1) hn
    rw [RowInsertionMachine.pivotEncoding, ProductMachine.encoding_length]
    change (encodeNat b.pivot.val).length+(FoldMachine.encodeList RawFractionMachine.encoding (canonicalRow b.row)).length+1 ≤ _
    rw [PrefixCodec.encodeNat_length]
    unfold basisItemLength
    omega
  have hmap := FoldMachine.encodeList_map_length_le RowInsertionMachine.pivotEncoding
    RowInsertionMachine.canonicalPivot (rowReduce rows) (basisItemLength N) hpivot
  have hrows := (echelon_length_le (rowReduce_echelon rows)).trans hn
  have hbas : (RowInsertionMachine.basisEncoding.encode (RowInsertionMachine.canonicalBasis (rowReduce rows))).length ≤
      N*(basisItemLength N+1) := hmap.trans (Nat.mul_le_mul_right _ hrows)
  rw [stateEncoding, ProductMachine.encoding_length, hcols, hbasis, columns_encoded_length]
  unfold prefixLength
  omega

noncomputable def entryBitsPolynomial : Polynomial ℕ :=
  2*(Polynomial.X*Polynomial.X+Polynomial.X*Polynomial.X+
    Polynomial.X*(2*Polynomial.X*Polynomial.X+1)*(Polynomial.X+Polynomial.X))+4

noncomputable def prefixPolynomial : Polynomial ℕ :=
  2*Polynomial.X+Polynomial.X*(Polynomial.X+Polynomial.X*(entryBitsPolynomial+1)+2)+1

theorem prefixSizeBound :
    FoldMachine.InitialPrefixSizeBound rowEncoding stateEncoding step ([],[]) prefixPolynomial := by
  intro xs before after hdecomp
  let N := ((FoldMachine.initializedEncoding rowEncoding stateEncoding ([],[])).encode xs).length
  have hN : N = (FoldMachine.encodeList rowEncoding xs).length+2 := by
    change ((ProductMachine.encoding (FoldMachine.listEncoding rowEncoding) stateEncoding).encode (xs,([],[]))).length = _
    rw [ProductMachine.encoding_length]
    rfl
  have hbefore : (FoldMachine.encodeList rowEncoding before).length ≤ N := by
    rw [hdecomp, FoldMachine.encodeList_append, List.length_append] at hN
    omega
  have hitems : ∀ row ∈ before, (FoldMachine.encodeList RawFractionMachine.encoding row).length ≤ N := by
    intro row hr
    exact (FoldMachine.item_length_le_encodeList_length rowEncoding before row hr).trans hbefore
  have hrep := fold_represented before N hitems
  have hc : before.length ≤ N := (FoldMachine.length_le_encodeList_length rowEncoding before).trans hbefore
  have hout := represented_encoded_length _ N before.length hrep hc
  simpa only [prefixPolynomial, entryBitsPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, prefixLength, basisItemLength,
    entryBits, eliminationEntryBits] using hout

end ImpDichotomy.Complexity.RowReductionMachine
