import ImpDichotomy.Complexity.MachineRowInsertionStep
import ImpDichotomy.Complexity.RowDataCommonDenominator

/-! # Uniform polynomial state bounds for arbitrary binary row insertion

Every current-row coordinate has one shared integer denominator. Each source
basis row increases its width by at most `N*(N+1)+1`, and there are at most N
separator-delimited iterations. The estimate even permits a normalized row
append at every iteration, giving a generous polynomial bound without a
once-only control invariant.
-/

namespace ImpDichotomy.Complexity.RowInsertionMachine

open Turing Computability
open RationalRowMachine

abbrev wordLength (row : RowData) : ℕ := (FoldMachine.encodeList RawFractionMachine.encoding row).length
abbrev basisLength (bs : List PivotData) : ℕ := (FoldMachine.encodeList pivotEncoding bs).length

def sourceCommonWidth (N : ℕ) : ℕ := N*(N+1)
def commonWidth (N : ℕ) : ℕ := sourceCommonWidth N + N*(sourceCommonWidth N+1)
def newPivotLength (N F : ℕ) : ℕ := N+N*(2*F+5)+1

def prefixLength (N : ℕ) : ℕ :=
  2*N + N*(2*commonWidth N+5) + N*(N+newPivotLength N (commonWidth N)+2)+3

theorem pivot_row_word_le (b : PivotData) (N : ℕ) (hb : (pivotEncoding.encode b).length ≤ N) : wordLength b.2 ≤ N := by
  rw [pivotEncoding, ProductMachine.encoding_length] at hb
  change (encodeNat b.1).length + wordLength b.2 + 1 ≤ N at hb
  omega

theorem pivot_common_bound (b : PivotData) (N : ℕ) (hb : (pivotEncoding.encode b).length ≤ N) :
    HasCommonDataBound b.2 (sourceCommonWidth N) := by
  have hw := pivot_row_word_le b N hb
  have hc := commonDataBound_of_encoded_length b.2 N hw
  have hl : b.2.length ≤ N := (FoldMachine.length_le_encodeList_length RawFractionMachine.encoding b.2).trans hw
  exact commonDataBound_mono b.2 hc (Nat.mul_le_mul_left N (Nat.add_le_add_right hl 1))

private theorem append_one_length (out : List PivotData) (b : PivotData) :
    basisLength (out ++ [b]) = basisLength out + (pivotEncoding.encode b).length+1 := by
  simp only [basisLength, FoldMachine.encodeList_append, FoldMachine.encodeList_cons,
    FoldMachine.encodeList_nil, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

private theorem append_two_length (out : List PivotData) (b c : PivotData) :
    basisLength (out ++ [b,c]) = basisLength out + (pivotEncoding.encode b).length + (pivotEncoding.encode c).length+2 := by
  simp only [basisLength, FoldMachine.encodeList_append, FoldMachine.encodeList_cons,
    FoldMachine.encodeList_nil, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

/-- One actual body execution preserves a common denominator and increases
the output-list size by a bounded amount, on arbitrary raw row data. -/
theorem step_bounds (b : PivotData) (state : State) (N E F C : ℕ)
    (hb : (pivotEncoding.encode b).length ≤ N) (hlen : state.1.length ≤ N)
    (hcommon : HasCommonDataBound state.1 E) (hEF : E ≤ F)
    (hrow : wordLength state.1 ≤ N+state.1.length*(2*E+5))
    (hout : basisLength state.2.2 ≤ C) :
    let next := step (b,state)
    HasCommonDataBound next.1 (E+sourceCommonWidth N+1) ∧
    next.1.length = state.1.length ∧
    wordLength next.1 ≤ N+state.1.length*(2*(E+sourceCommonWidth N+1)+5) ∧
    basisLength next.2.2 ≤ C+N+newPivotLength N F+2 := by
  rcases state with ⟨row,done,out⟩
  dsimp only at hlen hcommon hrow hout
  have hcommon' := commonDataBound_mono row hcommon (show E ≤ E+sourceCommonWidth N+1 by omega)
  have hmul := Nat.mul_le_mul_left row.length (show 2*E+5 ≤ 2*(E+sourceCommonWidth N+1)+5 by omega)
  have hrow' : wordLength row ≤ N+row.length*(2*(E+sourceCommonWidth N+1)+5) := hrow.trans (Nat.add_le_add_left hmul N)
  have hout' : basisLength (out ++ [b]) ≤ C+N+newPivotLength N F+2 := by
    rw [append_one_length]
    omega
  by_cases hd : done
  · simp only [step, hd, ↓reduceIte]
    exact ⟨hcommon', trivial, hrow', hout'⟩
  · by_cases hn : (RowPivotMachine.normalize row).1
    · by_cases hlt : (RowPivotMachine.normalize row).2.1 < b.1
      · simp only [step, hd, Bool.false_eq_true, ↓reduceIte, hn, hlt]
        refine ⟨hcommon', trivial, hrow', ?_⟩
        have hp := normalized_pivot_encoded_length row E F N hcommon hEF hlen hn
        rw [append_two_length]
        change (pivotEncoding.encode (RowPivotMachine.normalize row).2).length ≤ newPivotLength N F at hp
        omega
      · simp only [step, hd, Bool.false_eq_true, ↓reduceIte, hn, hlt]
        have hcancel := commonDataBound_cancel row b.2 b.1 hcommon (pivot_common_bound b N hb)
        have hw := commonDataBound_encoded_length _ _ hcancel (cancelAt_isCanonical row b.2 b.1)
        refine ⟨hcancel, cancelAt_length _ _ _, ?_, hout'⟩
        rw [cancelAt_length] at hw
        exact hw.trans (Nat.le_add_left _ _)
    · simp only [step, hd, Bool.false_eq_true, ↓reduceIte, hn]
      exact ⟨hcommon', trivial, hrow', hout'⟩

/-- Quantitative fold invariant, uniformly over every initial accumulator. -/
theorem fold_bounds (bs : List PivotData) (state : State) (N E F C : ℕ)
    (hb : ∀ b ∈ bs, (pivotEncoding.encode b).length ≤ N) (hlen : state.1.length ≤ N)
    (hcommon : HasCommonDataBound state.1 E)
    (hcap : E+bs.length*(sourceCommonWidth N+1) ≤ F)
    (hrow : wordLength state.1 ≤ N+state.1.length*(2*E+5))
    (hout : basisLength state.2.2 ≤ C) :
    let final := FoldMachine.fold step bs state
    HasCommonDataBound final.1 (E+bs.length*(sourceCommonWidth N+1)) ∧
    final.1.length = state.1.length ∧
    wordLength final.1 ≤ N+state.1.length*(2*(E+bs.length*(sourceCommonWidth N+1))+5) ∧
    basisLength final.2.2 ≤ C+bs.length*(N+newPivotLength N F+2) := by
  induction bs generalizing state E C with
  | nil => simpa only [FoldMachine.fold_nil, List.length_nil, Nat.zero_mul, Nat.add_zero] using
      (show HasCommonDataBound state.1 E ∧ state.1.length = state.1.length ∧
        wordLength state.1 ≤ N+state.1.length*(2*E+5) ∧ basisLength state.2.2 ≤ C from ⟨hcommon,rfl,hrow,hout⟩)
  | cons b bs ih =>
    have hstep := step_bounds b state N E F C (hb b List.mem_cons_self) hlen hcommon (by omega) hrow hout
    obtain ⟨hcom, hlength, hword, houtput⟩ := hstep
    have htail := ih (step (b,state)) (E+sourceCommonWidth N+1) (C+N+newPivotLength N F+2)
      (fun c hc => hb c (List.mem_cons_of_mem _ hc)) (by simpa only [hlength] using hlen) hcom
      (by simp only [List.length_cons] at hcap; nlinarith only [hcap])
      (by simpa only [hlength] using hword) houtput
    rw [FoldMachine.fold_cons]
    simp only [List.length_cons]
    obtain ⟨hc, hl, hw, ho⟩ := htail
    have he : E+sourceCommonWidth N+1+bs.length*(sourceCommonWidth N+1) =
        E+(bs.length+1)*(sourceCommonWidth N+1) := by ring
    rw [he] at hc hw
    refine ⟨hc, hl.trans hlength, ?_, ?_⟩
    · simpa only [hlength] using hw
    · have heout : C+N+newPivotLength N F+2+bs.length*(N+newPivotLength N F+2) =
          C+(bs.length+1)*(N+newPivotLength N F+2) := by ring
      rwa [heout] at ho

noncomputable def commonWidthPolynomial : Polynomial ℕ :=
  Polynomial.X*(Polynomial.X+1) + Polynomial.X*(Polynomial.X*(Polynomial.X+1)+1)

noncomputable def prefixPolynomial : Polynomial ℕ :=
  2*Polynomial.X + Polynomial.X*(2*commonWidthPolynomial+5) +
    Polynomial.X*(Polynomial.X+(Polynomial.X+Polynomial.X*(2*commonWidthPolynomial+5)+1)+2)+3

theorem prefixSizeBound :
    FoldMachine.PrefixSizeBound pivotEncoding stateEncoding step prefixPolynomial := by
  intro bs state before after hdecomp
  let N := ((FoldMachine.inputEncoding pivotEncoding stateEncoding).encode (bs,state)).length
  have hN : N = basisLength bs + wordLength state.1 + basisLength state.2.2+4 := by
    simp only [N, FoldMachine.inputEncoding, ProductMachine.encoding_length, stateEncoding]
    change basisLength bs + (wordLength state.1+(1+basisLength state.2.2+1)+1)+1 = _
    omega
  have hbefore : basisLength before ≤ N := by
    rw [hdecomp] at hN
    simp only [basisLength, FoldMachine.encodeList_append, List.length_append] at hN
    change (FoldMachine.encodeList pivotEncoding before).length ≤ N
    omega
  have hb : ∀ b ∈ before, (pivotEncoding.encode b).length ≤ N := by
    intro b hb
    exact (FoldMachine.item_length_le_encodeList_length pivotEncoding before b hb).trans hbefore
  have hcount : before.length ≤ N := (FoldMachine.length_le_encodeList_length pivotEncoding before).trans hbefore
  have hrowN : wordLength state.1 ≤ N := by omega
  have hrowcount : state.1.length ≤ N := (FoldMachine.length_le_encodeList_length RawFractionMachine.encoding state.1).trans hrowN
  have hcommon := commonDataBound_of_encoded_length state.1 N hrowN
  have hcommon' : HasCommonDataBound state.1 (sourceCommonWidth N) :=
    commonDataBound_mono state.1 hcommon (Nat.mul_le_mul_left N (Nat.add_le_add_right hrowcount 1))
  have hcap : sourceCommonWidth N+before.length*(sourceCommonWidth N+1) ≤ commonWidth N :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hcount) _
  have h := fold_bounds before state N (sourceCommonWidth N) (commonWidth N) N hb hrowcount hcommon' hcap
    (hrowN.trans (Nat.le_add_right _ _)) (by omega)
  obtain ⟨_hc, _hlen, hr, ho⟩ := h
  have hmul := Nat.mul_le_mul hrowcount (show
    2*(sourceCommonWidth N+before.length*(sourceCommonWidth N+1))+5 ≤ 2*commonWidth N+5 by omega)
  have hr' : wordLength (FoldMachine.fold step before state).1 ≤ N+N*(2*commonWidth N+5) :=
    hr.trans (Nat.add_le_add_left hmul N)
  have hmout := Nat.mul_le_mul_right (N+newPivotLength N (commonWidth N)+2) hcount
  have ho' : basisLength (FoldMachine.fold step before state).2.2 ≤
      N+N*(N+newPivotLength N (commonWidth N)+2) := ho.trans (Nat.add_le_add_left hmout N)
  have hfinal : (stateEncoding.encode (FoldMachine.fold step before state)).length ≤ prefixLength N := by
    rw [stateEncoding, ProductMachine.encoding_length, ProductMachine.encoding_length]
    change wordLength (FoldMachine.fold step before state).1 +
      (1+basisLength (FoldMachine.fold step before state).2.2+1)+1 ≤ _
    unfold prefixLength
    omega
  simpa only [prefixPolynomial, commonWidthPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, prefixLength, commonWidth,
    sourceCommonWidth, newPivotLength] using hfinal

end ImpDichotomy.Complexity.RowInsertionMachine
