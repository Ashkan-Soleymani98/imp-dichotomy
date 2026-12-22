import ImpDichotomy.Complexity.CodecExact
import ImpDichotomy.Complexity.Syntax

/-!
# A concrete binary codec for complete ideal-membership inputs

The encoding is compositional: declarations are explicitly listed, numeric
magnitudes use binary codes, scopes retain relation names and their checked
arities, and factor lists retain their checked degree bound. Parsing checks
every dependent bound and rejects a nonempty unconsumed suffix.
-/

namespace ImpDichotomy.Complexity.BinaryInput

open PrefixCodec

def rationalDataEquiv : RationalCoefficient ≃
    {nd : ℤ × ℕ // 0 < nd.2} where
  toFun c := ⟨(c.numerator, c.denominator), c.denominator_pos⟩
  invFun nd := ⟨nd.val.1, nd.val.2, nd.property⟩
  left_inv c := by cases c; rfl
  right_inv nd := by rcases nd with ⟨⟨n, d⟩, h⟩; rfl

def rationalCodec : PrefixCodec RationalCoefficient :=
  (((PrefixCodec.int.prod PrefixCodec.nat).subtype (fun nd => 0 < nd.2)).ofEquiv
    rationalDataEquiv.symm)

theorem rationalCodec_length_le (c : RationalCoefficient) :
    (rationalCodec.encode c).length ≤
      2 * Nat.size c.numerator.natAbs + 2 * Nat.size c.denominator + 3 := by
  change (PrefixCodec.int.encode c.numerator ++ PrefixCodec.nat.encode c.denominator).length ≤ _
  rw [List.length_append, PrefixCodec.nat_length]
  have h := PrefixCodec.int_length_le c.numerator
  omega

def termDataEquiv (X : Type) (d : ℕ) :
    Term X d ≃ {cf : RationalCoefficient × List X // cf.2.length ≤ d} where
  toFun t := ⟨(t.coefficient, t.factors), t.degree_le⟩
  invFun cf := ⟨cf.val.1, cf.val.2, cf.property⟩
  left_inv t := by cases t; rfl
  right_inv cf := by rcases cf with ⟨⟨c, f⟩, h⟩; rfl

def termCodec {X : Type} (C : PrefixCodec X) (d : ℕ) : PrefixCodec (Term X d) :=
  ((rationalCodec.prod (PrefixCodec.list C)).subtype (fun cf => cf.2.length ≤ d)).ofEquiv
    (termDataEquiv X d).symm

def sparseDataEquiv (X : Type) (d : ℕ) : SparsePolynomial X d ≃ List (Term X d) where
  toFun f := f.terms
  invFun terms := ⟨terms⟩
  left_inv f := by cases f; rfl
  right_inv _ := rfl

def sparseCodec {X : Type} (C : PrefixCodec X) (d : ℕ) :
    PrefixCodec (SparsePolynomial X d) :=
  (PrefixCodec.list (termCodec C d)).ofEquiv (sparseDataEquiv X d).symm

def constraintDataEquiv {D : Type} (Γ : Language D) (n : ℕ) :
    Constraint Γ (Fin n) ≃ (r : Fin Γ.relationCount) × (Fin (Γ.arity r) → Fin n) where
  toFun c := ⟨c.symbol, c.scope⟩
  invFun rs := ⟨rs.1, rs.2⟩
  left_inv c := by cases c; rfl
  right_inv rs := by cases rs; rfl

def constraintCodec {D : Type} (Γ : Language D) (n : ℕ) :
    PrefixCodec (Constraint Γ (Fin n)) :=
  ((PrefixCodec.fin Γ.relationCount).sigma
    (fun r => PrefixCodec.vector (PrefixCodec.fin n) (Γ.arity r))).ofEquiv
      (constraintDataEquiv Γ n).symm

def inputDataEquiv {D : Type} (Γ : Language D) (d : ℕ) :
    Input Γ d ≃ (ds : List Unit) ×
      (List (Constraint Γ (Fin ds.length)) × SparsePolynomial (Fin ds.length) d) where
  toFun q := ⟨q.declarations, q.constraints, q.polynomial⟩
  invFun data := ⟨data.1, data.2.1, data.2.2⟩
  left_inv q := by cases q; rfl
  right_inv data := by rcases data with ⟨ds, cs, f⟩; rfl

def inputDataCodec {D : Type} (Γ : Language D) (d : ℕ) :
    PrefixCodec ((ds : List Unit) ×
      (List (Constraint Γ (Fin ds.length)) × SparsePolynomial (Fin ds.length) d)) :=
  (PrefixCodec.list PrefixCodec.unit).sigma (fun ds =>
    (PrefixCodec.list (constraintCodec Γ ds.length)).prod
      (sparseCodec (PrefixCodec.fin ds.length) d))

def inputCodec {D : Type} (Γ : Language D) (d : ℕ) : PrefixCodec (Input Γ d) :=
  (inputDataCodec Γ d).ofEquiv (inputDataEquiv Γ d).symm

def inputEncoding {D : Type} (Γ : Language D) (d : ℕ) :
    Computability.FinEncoding (Input Γ d) := (inputCodec Γ d).toFinEncoding

theorem rationalCodec_exact : rationalCodec.Exact :=
  ((PrefixCodec.int_exact.prod PrefixCodec.nat_exact).subtype _).ofEquiv _

theorem termCodec_exact {X : Type} {C : PrefixCodec X} (hC : C.Exact) (d : ℕ) :
    (termCodec C d).Exact :=
  ((rationalCodec_exact.prod hC.list).subtype _).ofEquiv _

theorem sparseCodec_exact {X : Type} {C : PrefixCodec X} (hC : C.Exact) (d : ℕ) :
    (sparseCodec C d).Exact := (termCodec_exact hC d).list.ofEquiv _

theorem constraintCodec_exact {D : Type} (Γ : Language D) (n : ℕ) :
    (constraintCodec Γ n).Exact :=
  ((PrefixCodec.fin_exact Γ.relationCount).sigma
    (fun r => (PrefixCodec.fin_exact n).vector (Γ.arity r))).ofEquiv _

theorem inputCodec_exact {D : Type} (Γ : Language D) (d : ℕ) :
    (inputCodec Γ d).Exact :=
  (PrefixCodec.unit_exact.list.sigma (fun ds =>
    (constraintCodec_exact Γ ds.length).list.prod
      (sparseCodec_exact (PrefixCodec.fin_exact ds.length) d))).ofEquiv _

@[simp]
theorem input_decode_encode {D : Type} (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    (inputCodec Γ d).decode ((inputCodec Γ d).encode q) = some q :=
  PrefixCodec.decode_encode _ _

theorem input_encode_injective {D : Type} (Γ : Language D) (d : ℕ) :
    Function.Injective (inputCodec Γ d).encode := PrefixCodec.encode_injective _

/-- The parser accepts exactly canonical complete encodings. -/
theorem input_decode_eq_some_iff {D : Type} (Γ : Language D) (d : ℕ)
    (bits : Bits) (q : Input Γ d) :
    (inputCodec Γ d).decode bits = some q ↔ bits = (inputCodec Γ d).encode q := by
  constructor
  · exact (inputCodec_exact Γ d).decode bits q
  · intro h
    rw [h, input_decode_encode]

theorem termCodec_length {X : Type} (C : PrefixCodec X) (d : ℕ) (t : Term X d) :
    ((termCodec C d).encode t).length = (rationalCodec.encode t.coefficient).length +
      t.factors.length + 1 + (t.factors.map fun x => (C.encode x).length).sum := by
  change (rationalCodec.encode t.coefficient ++ (PrefixCodec.list C).encode t.factors).length = _
  simp [Nat.add_assoc]

theorem constraintCodec_length {D : Type} (Γ : Language D) (n : ℕ)
    (c : Constraint Γ (Fin n)) :
    ((constraintCodec Γ n).encode c).length = 2 * Nat.size c.symbol.val + 1 +
      (Γ.arity c.symbol + 1 +
        ((List.ofFn c.scope).map fun i => 2 * Nat.size i.val + 1).sum) := by
  change ((PrefixCodec.fin Γ.relationCount).encode c.symbol ++
    (PrefixCodec.vector (PrefixCodec.fin n) (Γ.arity c.symbol)).encode c.scope).length = _
  simp [PrefixCodec.fin]

theorem inputCodec_length {D : Type} (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    ((inputCodec Γ d).encode q).length = q.declarations.length + 1 +
      ((PrefixCodec.list (constraintCodec Γ q.declarations.length)).encode q.constraints).length +
      ((sparseCodec (PrefixCodec.fin q.declarations.length) d).encode q.polynomial).length := by
  change ((PrefixCodec.list PrefixCodec.unit).encode q.declarations ++
    ((PrefixCodec.list (constraintCodec Γ q.declarations.length)).encode q.constraints ++
      (sparseCodec (PrefixCodec.fin q.declarations.length) d).encode q.polynomial)).length = _
  simp [List.length_append, Nat.add_assoc, PrefixCodec.unit]

/-- Explicit declarations prevent a short binary integer from hiding many variables. -/
theorem declarations_le_input_length {D : Type} (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    q.declarations.length ≤ ((inputCodec Γ d).encode q).length := by
  rw [inputCodec_length]
  omega

/-- The variable bound holds for every successful parse, not only canonical codes. -/
theorem parsed_declarations_le_input_length {D : Type} (Γ : Language D) (d : ℕ)
    (input rest : Bits) (q : Input Γ d)
    (h : (inputCodec Γ d).parse input = some (q, rest)) :
    q.declarations.length ≤ input.length := by
  have hraw := (PrefixCodec.ofEquiv_parse_eq_some_iff
    (inputDataCodec Γ d) (inputDataEquiv Γ d).symm input q rest).mp h
  obtain ⟨middle, hfirst⟩ := PrefixCodec.sigma_parse_left
    (PrefixCodec.list PrefixCodec.unit)
    (fun ds => (PrefixCodec.list (constraintCodec Γ ds.length)).prod
      (sparseCodec (PrefixCodec.fin ds.length) d)) input (inputDataEquiv Γ d q) rest hraw
  exact PrefixCodec.list_parse_length PrefixCodec.unit input q.declarations middle hfirst

theorem decoded_declarations_le_input_length {D : Type} (Γ : Language D) (d : ℕ)
    (input : Bits) (q : Input Γ d)
    (h : (inputCodec Γ d).decode input = some q) :
    q.declarations.length ≤ input.length :=
  parsed_declarations_le_input_length Γ d input [] q
    ((PrefixCodec.decode_eq_some_iff _ _ _).mp h)

theorem constraints_le_input_length {D : Type} (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    q.constraints.length ≤ ((inputCodec Γ d).encode q).length := by
  rw [inputCodec_length, PrefixCodec.list_length]
  omega

theorem terms_le_input_length {D : Type} (Γ : Language D) (d : ℕ) (q : Input Γ d) :
    q.polynomial.terms.length ≤ ((inputCodec Γ d).encode q).length := by
  rw [inputCodec_length]
  have hterms : q.polynomial.terms.length ≤
      ((sparseCodec (PrefixCodec.fin q.declarations.length) d).encode q.polynomial).length := by
    change q.polynomial.terms.length ≤
      ((PrefixCodec.list (termCodec (PrefixCodec.fin q.declarations.length) d)).encode
        q.polynomial.terms).length
    rw [PrefixCodec.list_length]
    omega
  omega

theorem decoded_constraints_le_input_length {D : Type} (Γ : Language D) (d : ℕ)
    (input : Bits) (q : Input Γ d)
    (h : (inputCodec Γ d).decode input = some q) :
    q.constraints.length ≤ input.length := by
  rw [(input_decode_eq_some_iff Γ d input q).mp h]
  exact constraints_le_input_length Γ d q

theorem decoded_terms_le_input_length {D : Type} (Γ : Language D) (d : ℕ)
    (input : Bits) (q : Input Γ d)
    (h : (inputCodec Γ d).decode input = some q) :
    q.polynomial.terms.length ≤ input.length := by
  rw [(input_decode_eq_some_iff Γ d input q).mp h]
  exact terms_le_input_length Γ d q

/-- The complement language accepts precisely valid decoded inputs with a
nonzero solution witness. Malformed inputs are excluded from this language. -/
def nonmembershipLanguage {D : Type} (Γ : Language D) (d : ℕ) (label : D → ℚ) :
    DecisionLanguage :=
  {bits | ∃ q : Input Γ d, (inputCodec Γ d).decode bits = some q ∧
    q.polynomial.toMvPolynomial ∉ q.instance.vanishingIdeal label}

/-- Malformed bit strings are accepted in the membership language. This total
convention makes its complement exactly the nonmembership-witness language. -/
def membershipLanguage {D : Type} (Γ : Language D) (d : ℕ) (label : D → ℚ) :
    DecisionLanguage := (nonmembershipLanguage Γ d label)ᶜ

@[simp]
theorem encode_mem_nonmembershipLanguage {D : Type} (Γ : Language D) (d : ℕ)
    (label : D → ℚ) (q : Input Γ d) :
    (inputCodec Γ d).encode q ∈ nonmembershipLanguage Γ d label ↔
      q.polynomial.toMvPolynomial ∉ q.instance.vanishingIdeal label := by
  simp [nonmembershipLanguage]

@[simp]
theorem encode_mem_membershipLanguage {D : Type} (Γ : Language D) (d : ℕ)
    (label : D → ℚ) (q : Input Γ d) :
    (inputCodec Γ d).encode q ∈ membershipLanguage Γ d label ↔
      q.polynomial.toMvPolynomial ∈ q.instance.vanishingIdeal label := by
  classical
  simp [membershipLanguage]

theorem malformed_mem_membershipLanguage {D : Type} (Γ : Language D) (d : ℕ)
    (label : D → ℚ) (bits : Bits) (h : (inputCodec Γ d).decode bits = none) :
    bits ∈ membershipLanguage Γ d label := by
  simp [membershipLanguage, nonmembershipLanguage, h]

end ImpDichotomy.Complexity.BinaryInput
