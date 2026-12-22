import ImpDichotomy.Complexity.DivisionFreeBounds

/-!
# Division-free evaluation bounded by the actual binary input

Coefficient widths and the number of sparse terms are bounded by the checked
input codec length. For a fixed degree and fixed finite rational labeling,
the output numerator and denominator therefore have a quadratic bit bound
in the actual parsed input length. Arithmetic execution costs remain separate.
-/

namespace ImpDichotomy.Complexity

theorem nat_size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  apply Nat.size_le.mpr
  have hn : n < 2 ^ n.size := Nat.size_le.mp le_rfl
  have hp := Nat.two_pow_pos n.size
  rw [pow_succ]
  omega

theorem numerator_size_le_intCode_length (z : ℤ) :
    z.natAbs.size ≤ (PrefixCodec.int.encode z).length := by
  cases z with
  | ofNat n =>
    change n.size ≤ (PrefixCodec.int.encode (Int.ofNat n)).length
    simp only [PrefixCodec.int, List.length_cons, PrefixCodec.nat_length]
    omega
  | negSucc n =>
    simp only [PrefixCodec.int, List.length_cons, PrefixCodec.nat_length, Int.natAbs_negSucc]
    have h : n.succ.size ≤ n.size + 1 := nat_size_succ_le n
    omega

theorem coefficient_binaryWidth_le_code_length (c : RationalCoefficient) :
    c.binaryWidth ≤ (BinaryInput.rationalCodec.encode c).length := by
  change max c.numerator.natAbs.size c.denominator.size ≤
    (PrefixCodec.int.encode c.numerator ++ PrefixCodec.nat.encode c.denominator).length
  rw [List.length_append]
  apply max_le
  · exact (numerator_size_le_intCode_length c.numerator).trans (Nat.le_add_right _ _)
  · rw [PrefixCodec.nat_length]
    omega

theorem term_coefficient_binaryWidth_le_code_length {X : Type} (C : PrefixCodec X)
    (d : ℕ) (t : Term X d) : t.coefficient.binaryWidth ≤ ((BinaryInput.termCodec C d).encode t).length := by
  have h := coefficient_binaryWidth_le_code_length t.coefficient
  rw [BinaryInput.termCodec_length]
  omega

theorem list_item_code_length_le {A : Type} (C : PrefixCodec A)
    (xs : List A) (a : A) (ha : a ∈ xs) :
    (C.encode a).length ≤ ((PrefixCodec.list C).encode xs).length := by
  induction xs with
  | nil => simp only [List.not_mem_nil] at ha
  | cons x rest ih =>
    change (C.encode a).length ≤ (PrefixCodec.encodeList C (x :: rest)).length
    simp only [PrefixCodec.encodeList, List.length_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | htail
    · omega
    · have h := ih htail
      change (C.encode a).length ≤ (PrefixCodec.encodeList C rest).length at h
      omega

theorem input_coefficient_binaryWidth_le {D : Type} {Γ : Language D} {d : ℕ}
    (q : Input Γ d) (t : Term (Fin q.declarations.length) d) (ht : t ∈ q.polynomial.terms) :
    t.coefficient.binaryWidth ≤ ((BinaryInput.inputCodec Γ d).encode q).length := by
  let C := BinaryInput.termCodec (PrefixCodec.fin q.declarations.length) d
  have hterm := term_coefficient_binaryWidth_le_code_length
    (PrefixCodec.fin q.declarations.length) d t
  have hlist := list_item_code_length_le C q.polynomial.terms t ht
  have hpoly : ((PrefixCodec.list C).encode q.polynomial.terms).length ≤
      ((BinaryInput.inputCodec Γ d).encode q).length := by
    change ((BinaryInput.sparseCodec (PrefixCodec.fin q.declarations.length) d).encode q.polynomial).length ≤ _
    rw [BinaryInput.inputCodec_length]
    omega
  exact hterm.trans (hlist.trans hpoly)

def rationalLabelWidth {D : Type} [Fintype D] (label : D → RationalCoefficient) : ℕ :=
  ∑ a, (label a).binaryWidth

theorem label_fits_rationalLabelWidth {D : Type} [Fintype D]
    (label : D → RationalCoefficient) (a : D) : (label a).Fits (rationalLabelWidth label) :=
  (label a).fits_binaryWidth.mono
    (Finset.single_le_sum (fun b _ => Nat.zero_le ((label b).binaryWidth)) (Finset.mem_univ a))

theorem input_rawValue_binaryWidth_le {D : Type} [Fintype D] {Γ : Language D} {d : ℕ}
    (label : D → RationalCoefficient) (q : Input Γ d) (assignment : Fin q.declarations.length → D) :
    (q.polynomial.rawValue (label ∘ assignment)).binaryWidth ≤
      ((BinaryInput.inputCodec Γ d).encode q).length *
        (((BinaryInput.inputCodec Γ d).encode q).length + d * rationalLabelWidth label + 1) + 1 := by
  have h := q.polynomial.rawValue_binaryWidth_le (label ∘ assignment)
    (rationalLabelWidth label) (((BinaryInput.inputCodec Γ d).encode q).length)
    (fun x => label_fits_rationalLabelWidth label (assignment x))
    (fun t ht => input_coefficient_binaryWidth_le q t ht)
  exact h.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (BinaryInput.terms_le_input_length Γ d q)) 1)

/-- The bound uses the actual accepted bit string, not a separate abstract
syntax-size parameter. Degree and finite labeling are fixed constants. -/
theorem decoded_rawValue_binaryWidth_le {D : Type} [Fintype D] {Γ : Language D} {d : ℕ}
    (label : D → RationalCoefficient) (bits : Bits) (q : Input Γ d)
    (hdecode : (BinaryInput.inputCodec Γ d).decode bits = some q)
    (assignment : Fin q.declarations.length → D) :
    (q.polynomial.rawValue (label ∘ assignment)).binaryWidth ≤
      bits.length * (bits.length + d * rationalLabelWidth label + 1) + 1 := by
  rw [(BinaryInput.input_decode_eq_some_iff Γ d bits q).mp hdecode]
  exact input_rawValue_binaryWidth_le label q assignment

theorem rational_code_length_le_binaryWidth (c : RationalCoefficient) :
    (BinaryInput.rationalCodec.encode c).length ≤ 4 * c.binaryWidth + 3 := by
  have h := BinaryInput.rationalCodec_length_le c
  have hn : c.numerator.natAbs.size ≤ c.binaryWidth := le_max_left _ _
  have hd : c.denominator.size ≤ c.binaryWidth := le_max_right _ _
  omega

theorem decoded_rawValue_code_length_le {D : Type} [Fintype D] {Γ : Language D} {d : ℕ}
    (label : D → RationalCoefficient) (bits : Bits) (q : Input Γ d)
    (hdecode : (BinaryInput.inputCodec Γ d).decode bits = some q)
    (assignment : Fin q.declarations.length → D) :
    (BinaryInput.rationalCodec.encode (q.polynomial.rawValue (label ∘ assignment))).length ≤
      4 * (bits.length * (bits.length + d * rationalLabelWidth label + 1) + 1) + 3 :=
  (rational_code_length_le_binaryWidth _).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 4 (decoded_rawValue_binaryWidth_le label bits q hdecode assignment)) 3)

end ImpDichotomy.Complexity
