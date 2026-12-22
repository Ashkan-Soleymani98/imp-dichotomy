import ImpDichotomy.Complexity.Syntax

/-!
# Executable checking of nonmembership certificates

The certificate explicitly lists one domain value per declared variable. The
verifier checks its length, all constraints, and exact nonzero evaluation.
Correctness is proved against `Instance.vanishingIdeal`. These semantic theorems
are not a proof of machine running time or of polynomial certificate bit length:
the bit-string codec and machine implementations remain separate obligations.
-/

namespace ImpDichotomy.Complexity

variable {D : Type} {Γ : Language D} {d : ℕ}

def certificateAssignment (q : Input Γ d) (certificate : List D)
    (h : certificate.length = q.declarations.length) : Fin q.declarations.length → D :=
  fun x => certificate.get ⟨x.val, by simpa only [h] using x.isLt⟩

def constraintCheck [DecidableEq D] {X : Type}
    (c : Constraint Γ X) (assignment : X → D) : Bool :=
  decide ((assignment ∘ c.scope) ∈ Γ.table c.symbol)

@[simp]
theorem constraintCheck_eq_true [DecidableEq D] {X : Type}
    (c : Constraint Γ X) (assignment : X → D) :
    constraintCheck c assignment = true ↔ c.Satisfied assignment := by
  simp [constraintCheck, Constraint.Satisfied]

/-- An executable verifier, without an assumed ideal-membership oracle. -/
def nonmembershipVerifier [DecidableEq D] (label : D → ℚ)
    (q : Input Γ d) (certificate : List D) : Bool :=
  if h : certificate.length = q.declarations.length then
    let assignment := certificateAssignment q certificate h
    q.constraints.all (fun c => constraintCheck c assignment) &&
      decide (q.polynomial.value (label ∘ assignment) ≠ 0)
  else false

theorem nonmembershipVerifier_eq_true_iff [DecidableEq D] (label : D → ℚ)
    (q : Input Γ d) (certificate : List D) :
    nonmembershipVerifier label q certificate = true ↔
      ∃ h : certificate.length = q.declarations.length,
        certificateAssignment q certificate h ∈ q.instance.Solutions ∧
        evaluate label (certificateAssignment q certificate h)
          q.polynomial.toMvPolynomial ≠ 0 := by
  by_cases h : certificate.length = q.declarations.length
  · simp [nonmembershipVerifier, h, Input.instance, Instance.Solutions,
      constraintCheck, Constraint.Satisfied, evaluate]
  · simp [nonmembershipVerifier, h]

def assignmentCertificate (q : Input Γ d) (assignment : Fin q.declarations.length → D) :
    List D :=
  List.ofFn assignment

@[simp]
theorem assignmentCertificate_length (q : Input Γ d)
    (assignment : Fin q.declarations.length → D) :
    (assignmentCertificate q assignment).length = q.declarations.length := by
  simp [assignmentCertificate]

@[simp]
theorem certificateAssignment_assignmentCertificate (q : Input Γ d)
    (assignment : Fin q.declarations.length → D)
    (h : (assignmentCertificate q assignment).length = q.declarations.length) :
    certificateAssignment q (assignmentCertificate q assignment) h = assignment := by
  funext x
  simp [certificateAssignment, assignmentCertificate]

theorem nonmembershipVerifier_sound [DecidableEq D] (label : D → ℚ)
    (q : Input Γ d) {certificate : List D}
    (h : nonmembershipVerifier label q certificate = true) :
    q.polynomial.toMvPolynomial ∉ q.instance.vanishingIdeal label := by
  obtain ⟨hlen, hsol, hnonzero⟩ :=
    (nonmembershipVerifier_eq_true_iff label q certificate).mp h
  exact (not_mem_vanishingIdeal_iff _ _ _).mpr
    ⟨certificateAssignment q certificate hlen, hsol, hnonzero⟩

/-- Every nonmember admits a certificate of exactly the number of declarations. -/
theorem nonmembershipVerifier_complete [DecidableEq D] (label : D → ℚ)
    (q : Input Γ d)
    (h : q.polynomial.toMvPolynomial ∉ q.instance.vanishingIdeal label) :
    ∃ certificate : List D, certificate.length = q.declarations.length ∧
      nonmembershipVerifier label q certificate = true := by
  obtain ⟨assignment, hsol, hnonzero⟩ := (not_mem_vanishingIdeal_iff _ _ _).mp h
  refine ⟨assignmentCertificate q assignment, assignmentCertificate_length _ _, ?_⟩
  apply (nonmembershipVerifier_eq_true_iff _ _ _).mpr
  refine ⟨assignmentCertificate_length _ _, ?_⟩
  simpa using And.intro hsol hnonzero

theorem not_mem_vanishingIdeal_iff_exists_accepted_certificate [DecidableEq D]
    (label : D → ℚ) (q : Input Γ d) :
    q.polynomial.toMvPolynomial ∉ q.instance.vanishingIdeal label ↔
      ∃ certificate : List D, nonmembershipVerifier label q certificate = true := by
  constructor
  · intro h
    obtain ⟨certificate, _, haccept⟩ := nonmembershipVerifier_complete label q h
    exact ⟨certificate, haccept⟩
  · rintro ⟨certificate, haccept⟩
    exact nonmembershipVerifier_sound label q haccept

/-- Fixed-width binary domain tags. Since the domain is fixed, a one-hot code is
an honest constant-width encoding; no logarithmic-cost primitive is assumed.
The enumeration is supplied explicitly rather than chosen noncomputably. -/
def domainTag {k : ℕ} (enumeration : D ≃ Fin k) (a : D) : List Bool :=
  List.ofFn fun i : Fin k => decide (enumeration a = i)

@[simp]
theorem domainTag_length {k : ℕ} (enumeration : D ≃ Fin k) (a : D) :
    (domainTag enumeration a).length = k := by
  simp [domainTag]

theorem domainTag_injective {k : ℕ} (enumeration : D ≃ Fin k) :
    Function.Injective (domainTag enumeration) := by
  intro a b h
  have hh := congrFun (List.ofFn_injective h) (enumeration a)
  have he : enumeration b = enumeration a := by simpa using hh.symm
  exact enumeration.injective he.symm

/-- Concatenate the fixed-width domain tags of a certificate. -/
def encodeCertificate {k : ℕ} (enumeration : D ≃ Fin k) : List D → List Bool
  | [] => []
  | a :: rest => domainTag enumeration a ++ encodeCertificate enumeration rest

@[simp]
theorem encodeCertificate_length {k : ℕ} (enumeration : D ≃ Fin k)
    (certificate : List D) :
    (encodeCertificate enumeration certificate).length = k * certificate.length := by
  induction certificate with
  | nil => simp [encodeCertificate]
  | cons a rest ih => simp [encodeCertificate, ih, Nat.mul_succ, Nat.add_comm]

theorem encodeCertificate_injective {k : ℕ} (enumeration : D ≃ Fin k)
    (hk : 0 < k) : Function.Injective (encodeCertificate enumeration) := by
  intro xs
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons y ys =>
          have hlen := congrArg List.length h
          simp only [encodeCertificate_length, List.length_nil, List.length_cons,
            Nat.mul_zero] at hlen
          have hpos := Nat.mul_pos hk (Nat.succ_pos ys.length)
          simp only [Nat.succ_eq_add_one] at hpos
          omega
  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil =>
          have hlen := congrArg List.length h
          simp only [encodeCertificate_length, List.length_nil, List.length_cons,
            Nat.mul_zero] at hlen
          have hpos := Nat.mul_pos hk (Nat.succ_pos xs.length)
          simp only [Nat.succ_eq_add_one] at hpos
          omega
      | cons y ys =>
          have htag : domainTag enumeration x = domainTag enumeration y := by
            have ht := congrArg (List.take k) h
            simpa [encodeCertificate, List.take_append] using ht
          have hxy := domainTag_injective enumeration htag
          subst y
          have htail : encodeCertificate enumeration xs = encodeCertificate enumeration ys :=
            List.append_cancel_left h
          exact congrArg (List.cons x) (ih htail)

/-- A nonmember has an accepted structured certificate whose concrete fixed-width
binary representation uses exactly `k * n` bits. Converting this into an NP
machine certificate still needs the input codec and verifier machine. -/
theorem exists_accepted_certificate_with_bit_length [DecidableEq D]
    {k : ℕ} (enumeration : D ≃ Fin k) (label : D → ℚ) (q : Input Γ d)
    (h : q.polynomial.toMvPolynomial ∉ q.instance.vanishingIdeal label) :
    ∃ certificate : List D, nonmembershipVerifier label q certificate = true ∧
      (encodeCertificate enumeration certificate).length = k * q.declarations.length := by
  obtain ⟨certificate, hlen, haccept⟩ := nonmembershipVerifier_complete label q h
  exact ⟨certificate, haccept, by simp [hlen]⟩

end ImpDichotomy.Complexity
