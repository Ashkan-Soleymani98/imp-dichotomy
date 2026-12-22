import ImpDichotomy.Complexity.CoreBitLanguage
import ImpDichotomy.Complexity.Syntax
import ImpDichotomy.Restriction

/-! # Exact unchanged bytes for Taylor-subdomain membership tests

Restriction retains declarations, relation names, ordered scopes, coefficients
and variable factors. The induced tables affect solutions but not the input
syntax. Encode agreement in both directions proves malformed equivalence on
every word; no input-validity convention changes during restriction.
-/

namespace ImpDichotomy.Complexity.TaylorSubdomainBinary

open Reduction

variable {D X : Type} [Fintype D] {Γ : Language D} {d : ℕ}

def restrictInput (A : Finset D) (q : Input Γ d) : Input (Γ.induced A) d :=
  ⟨q.declarations,q.constraints.map (CSPCoreBinary.restrictConstraint A),q.polynomial⟩

def includeInput (A : Finset D) (q : Input (Γ.induced A) d) : Input Γ d :=
  ⟨q.declarations,q.constraints.map (CSPCoreBinary.includeConstraint A),q.polynomial⟩

theorem restrictInput_solutions (A : Finset D) (q : Input Γ d) (a : Fin q.declarations.length → A) :
    a ∈ (restrictInput A q).instance.Solutions ↔ (fun x => (a x).val) ∈ q.instance.Solutions := by
  constructor
  · intro h c hc
    exact (CSPCoreBinary.restrictConstraint_satisfied A c a).mp (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · intro h c hc
    obtain ⟨c₀,hc₀,rfl⟩ := List.mem_map.mp hc
    exact (CSPCoreBinary.restrictConstraint_satisfied A c₀ a).mpr (h _ hc₀)

theorem restrictInput_encode (A : Finset D) (q : Input Γ d) :
    (BinaryInput.inputCodec (Γ.induced A) d).encode (restrictInput A q)=(BinaryInput.inputCodec Γ d).encode q := by
  rw [BinaryInput.Unbounded.input_encode_erase,BinaryInput.Unbounded.input_encode_erase]
  congr 1
  simp only [BinaryInput.Unbounded.eraseInput,restrictInput,List.map_map,Function.comp_def,
    BinaryInput.Unbounded.eraseConstraint,CSPCoreBinary.restrictConstraint]
  rfl

theorem includeInput_encode (A : Finset D) (q : Input (Γ.induced A) d) :
    (BinaryInput.inputCodec Γ d).encode (includeInput A q)=(BinaryInput.inputCodec (Γ.induced A) d).encode q := by
  rw [BinaryInput.Unbounded.input_encode_erase,BinaryInput.Unbounded.input_encode_erase]
  congr 1
  simp only [BinaryInput.Unbounded.eraseInput,includeInput,List.map_map,Function.comp_def,
    BinaryInput.Unbounded.eraseConstraint,CSPCoreBinary.includeConstraint]
  rfl

theorem decode_none_iff (A : Finset D) (bits : Bits) :
    (BinaryInput.inputCodec Γ d).decode bits=none ↔ (BinaryInput.inputCodec (Γ.induced A) d).decode bits=none := by
  constructor
  · intro h
    cases hq : (BinaryInput.inputCodec (Γ.induced A) d).decode bits with
    | none => rfl
    | some q =>
      have he := (BinaryInput.input_decode_eq_some_iff (Γ.induced A) d bits q).mp hq
      have hi : (BinaryInput.inputCodec Γ d).decode bits=some (includeInput A q) := by
        rw [he,← includeInput_encode A q]
        exact BinaryInput.input_decode_encode _ _ _
      rw [h] at hi
      cases hi
  · intro h
    cases hq : (BinaryInput.inputCodec Γ d).decode bits with
    | none => rfl
    | some q =>
      have he := (BinaryInput.input_decode_eq_some_iff Γ d bits q).mp hq
      have hi : (BinaryInput.inputCodec (Γ.induced A) d).decode bits=some (restrictInput A q) := by
        rw [he,← restrictInput_encode A q]
        exact BinaryInput.input_decode_encode _ _ _
      rw [h] at hi
      cases hi

theorem membership_iff_all_restrictions (label : D → ℚ) (hspan : SpanCondition Γ d label) (q : Input Γ d) :
    q.polynomial.toMvPolynomial ∈ q.instance.vanishingIdeal label ↔
      ∀ A : Finset D,IsTaylorSubdomain Γ A →
        (restrictInput A q).polynomial.toMvPolynomial ∈
          (restrictInput A q).instance.vanishingIdeal (fun a => label a.val) := by
  rw [mem_vanishingIdeal_iff_vanishes_on_taylor_subdomains d label hspan q.instance q.polynomial.toMvPolynomial
    (SparsePolynomial.totalDegree_toMvPolynomial_le q.polynomial)]
  constructor
  · intro h A hA
    apply (mem_vanishingIdeal _ _ _).mpr
    intro a ha
    exact h A hA (fun x => (a x).val) ((restrictInput_solutions A q a).mp ha) (fun x => (a x).property)
  · intro h A hA a ha hrange
    let a' : Fin q.declarations.length → A := fun x => ⟨a x,hrange x⟩
    have hsol : a' ∈ (restrictInput A q).instance.Solutions := (restrictInput_solutions A q a').mpr ha
    exact (mem_vanishingIdeal _ _ _).mp (h A hA) a' hsol

theorem membershipLanguage_iff_all_restrictions (label : D → ℚ) (hspan : SpanCondition Γ d label) (bits : Bits) :
    bits ∈ BinaryInput.membershipLanguage Γ d label ↔
      ∀ A : Finset D,IsTaylorSubdomain Γ A →
        bits ∈ BinaryInput.membershipLanguage (Γ.induced A) d (fun a => label a.val) := by
  cases hq : (BinaryInput.inputCodec Γ d).decode bits with
  | none =>
    apply iff_of_true (BinaryInput.malformed_mem_membershipLanguage Γ d label bits hq)
    intro A _
    exact BinaryInput.malformed_mem_membershipLanguage (Γ.induced A) d (fun a => label a.val) bits
      ((decode_none_iff A bits).mp hq)
  | some q =>
    have he := (BinaryInput.input_decode_eq_some_iff Γ d bits q).mp hq
    rw [he,BinaryInput.encode_mem_membershipLanguage]
    constructor
    · intro h A hA
      rw [← restrictInput_encode A q,BinaryInput.encode_mem_membershipLanguage]
      exact (membership_iff_all_restrictions label hspan q).mp h A hA
    · intro h
      apply (membership_iff_all_restrictions label hspan q).mpr
      intro A hA
      have hm := h A hA
      rw [← restrictInput_encode A q,BinaryInput.encode_mem_membershipLanguage] at hm
      exact hm

end ImpDichotomy.Complexity.TaylorSubdomainBinary
