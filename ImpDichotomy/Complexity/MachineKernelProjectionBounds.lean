import ImpDichotomy.Complexity.ClearEquationCommonDenominator

/-! # Uniform bit bounds for actual backward-substitution prefixes -/

namespace ImpDichotomy.Complexity.KernelProjectionMachine

open Turing Computability
open RationalRowMachine ClearEquationMachine

def EntryBound (row : RowData) (width : ℕ) : Prop :=
  ∀ a ∈ row, (RawFractionMachine.encode a).length ≤ width

def initialWidth (N : ℕ) : ℕ := N*(N+1)
def finalWidth (N : ℕ) : ℕ := initialWidth N+N*(initialWidth N+N+1)
def prefixLength (N : ℕ) : ℕ := N*(N+2*finalWidth N+5)

theorem row_encoded_length (row : RowData) (width : ℕ) (h : EntryBound row width) :
    (FoldMachine.encodeList RawFractionMachine.encoding row).length ≤ row.length*(width+1) := by
  simpa only [List.map_id] using FoldMachine.encodeList_map_length_le RawFractionMachine.encoding id row width h

theorem clear_entry_bound (b : RowInsertionMachine.PivotData) (v : RowData) (N E : ℕ)
    (h : EntryBound v (N+2*E+4)) (W : ℕ) (hnew : (RawFractionMachine.encode (replacement b v)).length ≤ 2*W+4)
    (hEW : E ≤ W) : EntryBound (clear (b,v)) (N+2*W+4) := by
  intro a ha
  rw [clear_eq_update] at ha
  rcases ListUpdateMachine.mem_update ha with rfl | ha
  · omega
  · have hh := h a ha
    omega

theorem fold_bounds (bs : List RowInsertionMachine.PivotData) (v : RowData) (N E : ℕ)
    (hb : ∀ b ∈ bs, (RowInsertionMachine.pivotEncoding.encode b).length ≤ N)
    (hc : HasCommonDataBound v E) (he : EntryBound v (N+2*E+4)) :
    let out := FoldMachine.fold (fun pair => clear pair) bs v
    HasCommonDataBound out (E+bs.length*(initialWidth N+N+1)) ∧
    out.length = v.length ∧ EntryBound out (N+2*(E+bs.length*(initialWidth N+N+1))+4) := by
  induction bs generalizing v E with
  | nil => simpa only [FoldMachine.fold_nil, List.length_nil, Nat.zero_mul, Nat.add_zero] using
      (show HasCommonDataBound v E ∧ v.length = v.length ∧ EntryBound v (N+2*E+4) from ⟨hc,rfl,he⟩)
  | cons b bs ih =>
    have hbword := RowInsertionMachine.pivot_row_word_le b N (hb b List.mem_cons_self)
    have hblen := (FoldMachine.length_le_encodeList_length RawFractionMachine.encoding b.2).trans hbword
    have hbcommon : HasCommonDataBound b.2 (initialWidth N) := RowInsertionMachine.pivot_common_bound b N (hb b List.mem_cons_self)
    obtain ⟨hnext, hrepl⟩ := clear_common_bound_and_replacement_length b v hc hbcommon hblen
    have hentry := clear_entry_bound b v N E he _ hrepl (by omega)
    have h := ih (clear (b,v)) (E+initialWidth N+N+1) (fun c hc => hb c (List.mem_cons_of_mem _ hc)) hnext hentry
    rw [FoldMachine.fold_cons]
    simp only [List.length_cons]
    obtain ⟨hc',hlen,he'⟩ := h
    have hexp : E+initialWidth N+N+1+bs.length*(initialWidth N+N+1) =
        E+(bs.length+1)*(initialWidth N+N+1) := by ring
    rw [hexp] at hc' he'
    exact ⟨hc',hlen.trans (clear_length b v),he'⟩

noncomputable def finalWidthPolynomial : Polynomial ℕ :=
  Polynomial.X*(Polynomial.X+1)+Polynomial.X*(Polynomial.X*(Polynomial.X+1)+Polynomial.X+1)

noncomputable def prefixPolynomial : Polynomial ℕ :=
  Polynomial.X*(Polynomial.X+2*finalWidthPolynomial+5)

theorem prefixSizeBound : FoldMachine.PrefixSizeBound RowInsertionMachine.pivotEncoding RationalRowMachine.encoding
    (fun pair => clear pair) prefixPolynomial := by
  intro bs v before after hdecomp
  let N := ((FoldMachine.inputEncoding RowInsertionMachine.pivotEncoding RationalRowMachine.encoding).encode (bs,v)).length
  have hN : N = (FoldMachine.encodeList RowInsertionMachine.pivotEncoding bs).length+
      (FoldMachine.encodeList RawFractionMachine.encoding v).length+1 := ProductMachine.encoding_length _ _ _
  have hbefore : (FoldMachine.encodeList RowInsertionMachine.pivotEncoding before).length ≤ N := by
    rw [hdecomp, FoldMachine.encodeList_append, List.length_append] at hN
    omega
  have hcount := (FoldMachine.length_le_encodeList_length RowInsertionMachine.pivotEncoding before).trans hbefore
  have hb : ∀ b ∈ before, (RowInsertionMachine.pivotEncoding.encode b).length ≤ N := by
    intro b hb
    exact (FoldMachine.item_length_le_encodeList_length RowInsertionMachine.pivotEncoding before b hb).trans hbefore
  have hvword : (FoldMachine.encodeList RawFractionMachine.encoding v).length ≤ N := by omega
  have hvlen := (FoldMachine.length_le_encodeList_length RawFractionMachine.encoding v).trans hvword
  have hvcommon := commonDataBound_of_encoded_length v N hvword
  have hvcommon' : HasCommonDataBound v (initialWidth N) :=
    commonDataBound_mono v hvcommon (Nat.mul_le_mul_left N (Nat.add_le_add_right hvlen 1))
  have hventry : EntryBound v (N+2*initialWidth N+4) := by
    intro a ha
    have h := (FoldMachine.item_length_le_encodeList_length RawFractionMachine.encoding v a ha).trans hvword
    change (RawFractionMachine.encode a).length ≤ N at h
    omega
  obtain ⟨_hc,hlen,he⟩ := fold_bounds before v N (initialWidth N) hb hvcommon' hventry
  have hcap : initialWidth N+before.length*(initialWidth N+N+1) ≤ finalWidth N :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) _
  have hfinalentry : EntryBound (FoldMachine.fold (fun pair => clear pair) before v) (N+2*finalWidth N+4) := by
    intro a ha
    have h := he a ha
    omega
  have hfinal := row_encoded_length _ _ hfinalentry
  rw [hlen] at hfinal
  have hmul := Nat.mul_le_mul_right (N+2*finalWidth N+5) hvlen
  have hout : (RationalRowMachine.encoding.encode (FoldMachine.fold (fun pair => clear pair) before v)).length ≤ prefixLength N :=
    hfinal.trans hmul
  simpa only [prefixPolynomial, finalWidthPolynomial, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, prefixLength, finalWidth, initialWidth] using hout

end ImpDichotomy.Complexity.KernelProjectionMachine
