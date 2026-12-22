import ImpDichotomy.Algorithm.FiniteEquationAssembly
import ImpDichotomy.Algebra.TaylorCyclic
import ImpDichotomy.Complexity.Syntax
import ImpDichotomy.FiniteGridIdeal
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Executable Taylor ideal membership relative to a pinned-CSP oracle

Sparse input terms are converted directly to indicator functionals using
computed finite local assignments. The global matrix, query row, and rational
elimination are all executable. Taylor-to-cyclic and prime existence occur only
in the correctness proof; neither a cyclic operation nor a matrix-correctness
assumption is an algorithm input. The pinned-CSP solver and binary machine-time
certificate remain separate obligations.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction ImpDichotomy.LinearAlgebra ImpDichotomy.Complexity
open scoped BigOperators

variable {n k d : ℕ} {D : Type}

def sparseTermSupport (t : Term (Fin n) d) : SmallSupport (Fin n) d :=
  ⟨t.factors.toFinset, (List.toFinset_card_le _).trans t.degree_le⟩

def sparseTermLocalValue (label : D → ℚ) (t : Term (Fin n) d)
    (a : (sparseTermSupport t).val → D) : ℚ :=
  (t.factors.attach.map (fun x => label (a ⟨x.val, List.mem_toFinset.mpr x.property⟩))).prod

theorem monomialValue_eq_prod {X : Type} (a : X → ℚ) (xs : List X) :
    monomialValue a xs = (xs.map a).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [monomialValue, ih]

theorem sparseTermLocalValue_restrict (label : D → ℚ) (t : Term (Fin n) d) (φ : Fin n → D) :
    sparseTermLocalValue label t (fun x => φ x.val) = monomialValue (label ∘ φ) t.factors := by
  rw [monomialValue_eq_prod]
  simp [sparseTermLocalValue, Function.comp_def]

def sparseTermFunctional (domain : D ≃ Fin k) (label : D → ℚ) (t : Term (Fin n) d) :
    IndicatorSpace (Fin n) D d →ₗ[ℚ] ℚ :=
  ∑ i : Fin (k ^ (sparseTermSupport t).val.card),
    (t.coefficient.value * sparseTermLocalValue label t
      ((finiteAssignmentIndex domain (sparseTermSupport t).val).symm i)) •
      ((LinearMap.proj ((finiteAssignmentIndex domain (sparseTermSupport t).val).symm i) :
        IndicatorBlock D (sparseTermSupport t) →ₗ[ℚ] ℚ).comp
        (LinearMap.proj (sparseTermSupport t) : IndicatorSpace (Fin n) D d →ₗ[ℚ]
          IndicatorBlock D (sparseTermSupport t)))

theorem sparseTermFunctional_indicator (domain : D ≃ Fin k) (label : D → ℚ)
    (t : Term (Fin n) d) (φ : Fin n → D) :
    sparseTermFunctional domain label t (indicator d φ) = t.value (label ∘ φ) := by
  classical
  let a : (sparseTermSupport t).val → D := fun x => φ x.val
  let e := finiteAssignmentIndex domain (sparseTermSupport t).val
  simp only [sparseTermFunctional, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (e a)]
  · change t.coefficient.value * sparseTermLocalValue label t (e.symm (e a)) *
      (Pi.single a (1 : ℚ) : IndicatorBlock D (sparseTermSupport t)) (e.symm (e a)) = _
    rw [e.symm_apply_apply]
    simp [a, Term.value, sparseTermLocalValue_restrict]
  · intro i hi hne
    have ha : a ≠ e.symm i := by
      intro h
      exact hne (by simpa using congrArg e h.symm)
    change t.coefficient.value * sparseTermLocalValue label t (e.symm i) *
      (Pi.single a (1 : ℚ) : IndicatorBlock D (sparseTermSupport t)) (e.symm i) = 0
    simp [Ne.symm ha]
  · simp

def sparseIndicatorFunctional (domain : D ≃ Fin k) (label : D → ℚ)
    (f : SparsePolynomial (Fin n) d) : IndicatorSpace (Fin n) D d →ₗ[ℚ] ℚ where
  toFun z := (f.terms.map (fun t => sparseTermFunctional domain label t z)).sum
  map_add' z w := by
    induction f.terms with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons]; rw [ih, map_add]; ring
  map_smul' c z := by
    induction f.terms with
    | nil => simp
    | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, map_smul]
        simp only [RingHom.id_apply, smul_eq_mul]
        ring

theorem sparseIndicatorFunctional_indicator (domain : D ≃ Fin k) (label : D → ℚ)
    (f : SparsePolynomial (Fin n) d) (φ : Fin n → D) :
    sparseIndicatorFunctional domain label f (indicator d φ) = f.value (label ∘ φ) := by
  rcases f with ⟨terms⟩
  induction terms with
  | nil => simp [sparseIndicatorFunctional, SparsePolynomial.value]
  | cons t ts ih =>
      simp_all [sparseIndicatorFunctional, SparsePolynomial.value, sparseTermFunctional_indicator]

def finiteSparseQueryRow (domain : D ≃ Fin k) (label : D → ℚ)
    (f : SparsePolynomial (Fin n) d) :
    Row (finiteIndicatorCoordinates (n := n) domain d).length :=
  functionalRow ((sparseIndicatorFunctional domain label f).comp
    (finiteIndicatorCoordinatesEquiv domain d).toLinearMap)

@[simp]
theorem rowDot_finiteSparseQueryRow (domain : D ≃ Fin k) (label : D → ℚ)
    (f : SparsePolynomial (Fin n) d)
    (v : Row (finiteIndicatorCoordinates (n := n) domain d).length) :
    rowDot (finiteSparseQueryRow domain label f) v =
      sparseIndicatorFunctional domain label f (finiteIndicatorCoordinatesEquiv domain d v) :=
  rowDot_functionalRow _ _

theorem sparse_mem_ideal_iff_indicatorSpan_le_ker {Γ : Language D}
    (domain : D ≃ Fin k) (label : D → ℚ) (P : Instance Γ (Fin n))
    (f : SparsePolynomial (Fin n) d) :
    f.toMvPolynomial ∈ P.vanishingIdeal label ↔
      indicatorSpan d P.Solutions ≤ LinearMap.ker (sparseIndicatorFunctional domain label f) := by
  rw [mem_vanishingIdeal]
  simp only [evaluate, SparsePolynomial.eval_toMvPolynomial]
  constructor
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    change sparseIndicatorFunctional domain label f (indicator d φ) = 0
    rw [sparseIndicatorFunctional_indicator]
    exact h φ hφ
  · intro h φ hφ
    have hi := h (Submodule.subset_span ⟨φ, hφ, rfl⟩)
    change sparseIndicatorFunctional domain label f (indicator d φ) = 0 at hi
    rwa [sparseIndicatorFunctional_indicator] at hi

/-- The complete executable rational test, relative only to the supplied
correct pinned-CSP oracle. The input syntax already certifies degree at most d. -/
def finiteTaylorMembershipCheck {Γ : Language D} (domain : D ≃ Fin k)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (label : D → ℚ) (f : SparsePolynomial (Fin n) d) : Bool :=
  let rows := finiteGlobalRows domain d P oracle horacle
  let query := finiteSparseQueryRow domain label f
  kernelAnnihilationCheck rows query

theorem finiteTaylorMembershipCheck_eq_true_iff {Γ : Language D}
    (domain : D ≃ Fin k) (hΓ : HasTaylor Γ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (label : D → ℚ) (f : SparsePolynomial (Fin n) d) :
    finiteTaylorMembershipCheck domain P oracle horacle label f = true ↔
      f.toMvPolynomial ∈ P.vanishingIdeal label := by
  letI := indexedDomainFintype domain
  obtain ⟨p, hsize, hp⟩ := Nat.exists_infinite_primes (Fintype.card D + 1)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht, hidem, hcyc⟩ := Algebra.hasTaylor_exists_prime_cyclic_polymorphism Γ hΓ hp
    (by omega)
  rw [finiteTaylorMembershipCheck, kernelAnnihilationCheck,
    rowSpanCheck_eq_true_iff, mem_rowSpan_iff_annihilates_commonKernel,
    finiteGlobalRows_commonKernel domain d t hcyc hidem ht P oracle horacle,
    sparse_mem_ideal_iff_indicatorSpan_le_ker domain label P f]
  simp only [Submodule.mem_comap, rowDot_finiteSparseQueryRow]
  constructor
  · intro h z hz
    obtain ⟨v, rfl⟩ := (finiteIndicatorCoordinatesEquiv domain d).surjective z
    exact h v hz
  · intro h v hv
    exact h hv

theorem finiteTaylorMembershipCheck_generated_iff {Γ : Language D}
    [Fintype D] [DecidableEq D] [Nonempty D]
    (domain : D ≃ Fin k) (hΓ : HasTaylor Γ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (label : D → ℚ) (hlabel : Function.Injective label) (f : SparsePolynomial (Fin n) d) :
    finiteTaylorMembershipCheck domain P oracle horacle label f = true ↔
      f.toMvPolynomial ∈ P.generatedIdeal label := by
  rw [generatedIdeal_eq_vanishingIdeal P label hlabel]
  exact finiteTaylorMembershipCheck_eq_true_iff domain hΓ P oracle horacle label f

/-- Arbitrary rational polynomials can be supplied by an exact sparse degree-d
presentation. Conversion to `MvPolynomial` occurs only in this specification. -/
theorem finiteTaylorMembershipCheck_presented_iff {Γ : Language D}
    (domain : D ≃ Fin k) (hΓ : HasTaylor Γ)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (label : D → ℚ) (f : SparsePolynomial (Fin n) d)
    (q : MvPolynomial (Fin n) ℚ) (hq : f.toMvPolynomial = q) :
    finiteTaylorMembershipCheck domain P oracle horacle label f = true ↔
      q ∈ P.vanishingIdeal label := by
  rw [← hq]
  exact finiteTaylorMembershipCheck_eq_true_iff domain hΓ P oracle horacle label f

def finiteTaylorInputCheck {Γ : Language D} (domain : D ≃ Fin k) (q : Input Γ d)
    (oracle : List (Fin q.declarations.length × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable q.instance pins)
    (label : D → ℚ) : Bool :=
  finiteTaylorMembershipCheck domain q.instance oracle horacle label q.polynomial

theorem finiteTaylorInputCheck_eq_true_iff {Γ : Language D}
    (domain : D ≃ Fin k) (hΓ : HasTaylor Γ) (q : Input Γ d)
    (oracle : List (Fin q.declarations.length × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable q.instance pins)
    (label : D → ℚ) :
    finiteTaylorInputCheck domain q oracle horacle label = true ↔
      q.polynomial.toMvPolynomial ∈ q.instance.vanishingIdeal label :=
  finiteTaylorMembershipCheck_eq_true_iff domain hΓ q.instance oracle horacle label q.polynomial

/-- The exact candidate-query budget for constructing every local pair table
once. This is not a claim about repeated evaluation of uncached functions. -/
def finiteProjectionTableQueryBudget (n k d : ℕ) : ℕ :=
  ((finiteSupports n d).map (fun S =>
    ((finiteSupports n d).map (fun T => k ^ (S.val.card + T.val.card))).sum)).sum

theorem finiteProjectionTableQueryBudget_eq (domain : D ≃ Fin k)
    (oracle : List (Fin n × D) → Bool) (d : ℕ) :
    letI := indexedDomainDecidableEq domain
    finiteProjectionTableQueryBudget n k d =
      ((finiteSupports n d).map (fun S =>
        ((finiteSupports n d).map (fun T =>
          (pairEdgeTable (finiteDomainAlphabet domain) oracle S.val T.val
            (finiteScopeIndex S.val) (finiteScopeIndex T.val)).oracleCalls)).sum)).sum := by
  letI := indexedDomainDecidableEq domain
  simp only [finiteProjectionTableQueryBudget, finiteProjectionPair_queryCount]

theorem finiteProjectionTableQueryBudget_le (n k d : ℕ) :
    finiteProjectionTableQueryBudget n k d ≤
      (∑ j : Fin (d + 1), n ^ j.val) ^ 2 * (k + 1) ^ (2 * d) := by
  have hw (S T : SmallSupport (Fin n) d) :
      k ^ (S.val.card + T.val.card) ≤ (k + 1) ^ (2 * d) :=
    (Nat.pow_le_pow_left (Nat.le_succ k) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) (by omega))
  calc
    finiteProjectionTableQueryBudget n k d ≤
        (finiteSupports n d).length * ((finiteSupports n d).length * (k + 1) ^ (2 * d)) :=
      listWeightSum_le_length_mul _ _ _ (fun S _ =>
        listWeightSum_le_length_mul _ _ _ (fun T _ => hw S T))
    _ ≤ (∑ j : Fin (d + 1), n ^ j.val) *
        ((∑ j : Fin (d + 1), n ^ j.val) * (k + 1) ^ (2 * d)) :=
      Nat.mul_le_mul (finiteSupports_length_le n d)
        (Nat.mul_le_mul_right _ (finiteSupports_length_le n d))
    _ = _ := by ring

/-- Number of local assignment summands in one evaluation of the sparse
query functional, before flattening it over the indicator coordinate basis. -/
def sparseQueryAssignmentBudget (k : ℕ) (f : SparsePolynomial (Fin n) d) : ℕ :=
  (f.terms.map (fun t => k ^ (sparseTermSupport t).val.card)).sum

theorem sparseQueryAssignmentBudget_le (k : ℕ) (f : SparsePolynomial (Fin n) d) :
    sparseQueryAssignmentBudget k f ≤ f.terms.length * (k + 1) ^ d := by
  apply listWeightSum_le_length_mul
  intro t ht
  exact (Nat.pow_le_pow_left (Nat.le_succ k) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos k) (sparseTermSupport t).property)

theorem finiteTaylorMembership_dimensions {Γ : Language D} (domain : D ≃ Fin k)
    (P : Instance Γ (Fin n)) (oracle : List (Fin n × D) → Bool)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins) :
    (finiteGlobalRows domain d P oracle horacle).length ≤
        (∑ j : Fin (d + 1), n ^ j.val) ^ 2 * (2 * (k + 1) ^ d) ∧
      (finiteIndicatorCoordinates (n := n) domain d).length ≤
        (∑ j : Fin (d + 1), n ^ j.val) * (k + 1) ^ d :=
  ⟨finiteGlobalRows_length_le domain d P oracle horacle,
    finiteIndicatorCoordinates_length_le domain d⟩

theorem finiteTaylorMembership_pinSize (S T : SmallSupport (Fin n) d)
    (a : S.val → D) (b : T.val → D) :
    (pairScopePins S.val T.val (finiteScopeIndex S.val) (finiteScopeIndex T.val) a b).length ≤ 2 * d :=
  pairScopePins_length_le_two_mul d S T _ _ a b

end ImpDichotomy.Algorithm
