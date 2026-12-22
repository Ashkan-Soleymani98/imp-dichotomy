import ImpDichotomy.Complexity.CertificateBits

/-!
# Division-free evaluation for nonmembership certificates

Unreduced numerator/positive-denominator pairs use only integer addition and
multiplication. Their numerator is zero exactly when their rational value is
zero. The resulting verifier agrees with the checked rational verifier,
without computing a gcd or normalizing any intermediate rational.
-/

namespace ImpDichotomy.Complexity

def RationalCoefficient.rawZero : RationalCoefficient := ⟨0, 1, by decide⟩

def RationalCoefficient.rawOne : RationalCoefficient := ⟨1, 1, by decide⟩

def RationalCoefficient.rawAdd (a b : RationalCoefficient) : RationalCoefficient :=
  ⟨a.numerator * (b.denominator : ℤ) + b.numerator * (a.denominator : ℤ),
    a.denominator * b.denominator, Nat.mul_pos a.denominator_pos b.denominator_pos⟩

def RationalCoefficient.rawMul (a b : RationalCoefficient) : RationalCoefficient :=
  ⟨a.numerator * b.numerator, a.denominator * b.denominator,
    Nat.mul_pos a.denominator_pos b.denominator_pos⟩

@[simp] theorem RationalCoefficient.value_rawZero : rawZero.value = 0 := by
  norm_num [rawZero, value]

@[simp] theorem RationalCoefficient.value_rawOne : rawOne.value = 1 := by
  norm_num [rawOne, value]

@[simp] theorem RationalCoefficient.value_rawAdd (a b : RationalCoefficient) :
    (a.rawAdd b).value = a.value + b.value := by
  have ha : (a.denominator : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt a.denominator_pos)
  have hb : (b.denominator : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.denominator_pos)
  simp only [rawAdd, value, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

@[simp] theorem RationalCoefficient.value_rawMul (a b : RationalCoefficient) :
    (a.rawMul b).value = a.value * b.value := by
  simp only [rawMul, value, Int.cast_mul, Nat.cast_mul]
  exact (div_mul_div_comm (a.numerator : ℚ) (a.denominator : ℚ)
    (b.numerator : ℚ) (b.denominator : ℚ)).symm

@[simp] theorem RationalCoefficient.value_eq_zero_iff (a : RationalCoefficient) :
    a.value = 0 ↔ a.numerator = 0 := by
  have hd : (a.denominator : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt a.denominator_pos)
  simp only [value, div_eq_zero_iff, hd, or_false, Int.cast_eq_zero]

def rawMonomialValue {X : Type} (assignment : X → RationalCoefficient) : List X → RationalCoefficient
  | [] => .rawOne
  | x :: rest => (assignment x).rawMul (rawMonomialValue assignment rest)

@[simp] theorem value_rawMonomialValue {X : Type} (assignment : X → RationalCoefficient) (xs : List X) :
    (rawMonomialValue assignment xs).value = monomialValue (fun x => (assignment x).value) xs := by
  induction xs with
  | nil => exact RationalCoefficient.value_rawOne
  | cons x rest ih => simp only [rawMonomialValue, RationalCoefficient.value_rawMul, monomialValue, ih]

def Term.rawValue {X : Type} {d : ℕ} (t : Term X d) (assignment : X → RationalCoefficient) :
    RationalCoefficient := t.coefficient.rawMul (rawMonomialValue assignment t.factors)

@[simp] theorem Term.value_rawValue {X : Type} {d : ℕ} (t : Term X d)
    (assignment : X → RationalCoefficient) :
    (t.rawValue assignment).value = t.value (fun x => (assignment x).value) := by
  simp only [rawValue, RationalCoefficient.value_rawMul, value_rawMonomialValue, Term.value]

def rawTermSum {X : Type} {d : ℕ} (assignment : X → RationalCoefficient) :
    List (Term X d) → RationalCoefficient
  | [] => .rawZero
  | t :: rest => (t.rawValue assignment).rawAdd (rawTermSum assignment rest)

@[simp] theorem value_rawTermSum {X : Type} {d : ℕ} (assignment : X → RationalCoefficient)
    (terms : List (Term X d)) :
    (rawTermSum assignment terms).value = (terms.map (fun t => t.value (fun x => (assignment x).value))).sum := by
  induction terms with
  | nil => exact RationalCoefficient.value_rawZero
  | cons t rest ih =>
    simp only [rawTermSum, RationalCoefficient.value_rawAdd, Term.value_rawValue,
      ih, List.map_cons, List.sum_cons]

def SparsePolynomial.rawValue {X : Type} {d : ℕ} (f : SparsePolynomial X d)
    (assignment : X → RationalCoefficient) : RationalCoefficient := rawTermSum assignment f.terms

@[simp] theorem SparsePolynomial.value_rawValue {X : Type} {d : ℕ} (f : SparsePolynomial X d)
    (assignment : X → RationalCoefficient) :
    (f.rawValue assignment).value = f.value (fun x => (assignment x).value) :=
  value_rawTermSum assignment f.terms

def divisionFreeNonmembershipVerifier {D : Type} [DecidableEq D] {Γ : Language D} {d : ℕ}
    (label : D → RationalCoefficient) (q : Input Γ d) (certificate : List D) : Bool :=
  if h : certificate.length = q.declarations.length then
    let assignment := certificateAssignment q certificate h
    q.constraints.all (fun c => constraintCheck c assignment) &&
      decide ((q.polynomial.rawValue (label ∘ assignment)).numerator ≠ 0)
  else false

theorem divisionFreeNonmembershipVerifier_eq {D : Type} [DecidableEq D]
    {Γ : Language D} {d : ℕ} (label : D → RationalCoefficient) (q : Input Γ d) (certificate : List D) :
    divisionFreeNonmembershipVerifier label q certificate =
      nonmembershipVerifier (fun a => (label a).value) q certificate := by
  unfold divisionFreeNonmembershipVerifier nonmembershipVerifier
  split_ifs with h
  · dsimp only
    congr 1
    apply decide_eq_decide.mpr
    have hz := RationalCoefficient.value_eq_zero_iff
      (q.polynomial.rawValue (label ∘ certificateAssignment q certificate h))
    simpa only [SparsePolynomial.value_rawValue, Function.comp_def] using not_congr hz.symm
  · rfl

def divisionFreeBinaryVerifier {D : Type} [DecidableEq D] {k : ℕ} {Γ : Language D} {d : ℕ}
    (enumeration : D ≃ Fin k) (label : D → RationalCoefficient) (input certificate : Bits) : Bool :=
  match (BinaryInput.inputCodec Γ d).decode input with
  | none => false
  | some q =>
    match decodeCertificate enumeration q.declarations.length certificate with
    | none => false
    | some values => divisionFreeNonmembershipVerifier label q values

theorem divisionFreeBinaryVerifier_eq {D : Type} [DecidableEq D]
    {k : ℕ} {Γ : Language D} {d : ℕ} (enumeration : D ≃ Fin k)
    (label : D → RationalCoefficient) (input certificate : Bits) :
    divisionFreeBinaryVerifier (Γ := Γ) (d := d) enumeration label input certificate =
      binaryNonmembershipVerifier (Γ := Γ) (d := d)
        enumeration (fun a => (label a).value) input certificate := by
  unfold divisionFreeBinaryVerifier binaryNonmembershipVerifier
  cases hq : (BinaryInput.inputCodec Γ d).decode input with
  | none => rfl
  | some q =>
    dsimp only
    cases hc : decodeCertificate enumeration q.declarations.length certificate with
    | none => rfl
    | some values => exact divisionFreeNonmembershipVerifier_eq label q values

/-- The existing genuine TM2/coNP bridge can use the division-free verifier.
The required whole-verifier machine certificate is kept explicit. -/
theorem membershipLanguage_inCoNP_of_divisionFree_polynomialTime
    {D : Type} [DecidableEq D] {k : ℕ} {Γ : Language D} {d : ℕ}
    (enumeration : D ≃ Fin k) (label : D → RationalCoefficient)
    (hpoly : PolynomialTime pairEncoding Computability.finEncodingBoolBool
      (fun xy : Bits × Bits => divisionFreeBinaryVerifier (Γ := Γ) (d := d)
        enumeration label xy.1 xy.2)) :
    InCoNP (BinaryInput.membershipLanguage Γ d (fun a => (label a).value)) := by
  apply membershipLanguage_inCoNP_of_verifier_polynomialTime enumeration (fun a => (label a).value)
  simpa only [divisionFreeBinaryVerifier_eq] using hpoly

end ImpDichotomy.Complexity
