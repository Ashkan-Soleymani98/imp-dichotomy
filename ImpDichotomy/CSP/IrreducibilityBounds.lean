import ImpDichotomy.CSP.CheckIrreducibility

/-!
# Concrete smaller-instance and query bounds for irreducibility checking

Every recursive input has strictly smaller maximum current-domain size. The
computed root cases, variable tables, and one-pass recursive query budget are
bounded by n·2^(k²), n²·2^(k²), and n²·2^(k²)·k respectively. These are exact
finite construction bounds, not a binary Turing-machine running-time claim.
-/

namespace ImpDichotomy.CSP

open Algorithm Algebra CongruenceCodes

variable {n k m : ℕ} {D : Type} [DecidableEq D]

private theorem sumMap_le_mul {A : Type} (xs : List A) (f : A → ℕ) (bound : ℕ)
    (h : ∀ a ∈ xs, f a ≤ bound) : (xs.map f).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))).trans_eq (Nat.add_comm _ _)

theorem irreducibilityRoots_length_le (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) : (irreducibilityRoots domain w P).length ≤ n * 2 ^ (k * k) := by
  rw [irreducibilityRoots, List.length_flatMap]
  simp only [List.length_map, List.length_attach]
  calc
    _ ≤ (finiteScopeEnumeration P.vars).length * 2 ^ (k * k) :=
      sumMap_le_mul _ _ _ (fun r _ => maximalRootPartitions_length_le domain w (P.domains r.val))
    _ = P.vars.card * 2 ^ (k * k) := by rw [finiteScopeEnumeration_length]
    _ ≤ n * 2 ^ (k * k) := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ P.vars)

theorem irreducibilityQueries_length_le (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    (irreducibilityQueries domain w P hP).length ≤ n ^ 2 * 2 ^ (k * k) := by
  rw [irreducibilityQueries, List.length_flatMap]
  calc
    _ ≤ (irreducibilityRoots domain w P).length * n := by
      apply sumMap_le_mul
      intro r hr
      simp only [List.length_map, finiteScopeEnumeration_length]
      simpa using Finset.card_le_univ (irreducibilityScope P hP r)
    _ ≤ (n * 2 ^ (k * k)) * n := Nat.mul_le_mul_right _ (irreducibilityRoots_length_le domain w P)
    _ = n ^ 2 * 2 ^ (k * k) := by ring

def irreducibilityRecursiveQueryBudget (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) : ℕ :=
  ((irreducibilityQueries domain w P hP).map (fun q => (P.domains q.variable.val).card)).sum

theorem irreducibilityRecursiveQueryBudget_le (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :
    irreducibilityRecursiveQueryBudget domain w P hP ≤ n ^ 2 * 2 ^ (k * k) * k := by
  letI := indexedDomainFintype domain
  calc
    _ ≤ (irreducibilityQueries domain w P hP).length * k := by
      apply sumMap_le_mul
      intro q hq
      simpa only [indexedDomainFintype_card] using Finset.card_le_univ (P.domains q.variable.val)
    _ ≤ _ := Nat.mul_le_mul_right _ (irreducibilityQueries_length_le domain w P hP)

def ScopedInstance.maxDomainSize (P : ScopedInstance (Fin n) D) : ℕ :=
  P.vars.sup (fun x => (P.domains x).card)

def IrreducibilityQuery.fiberInstance {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (a : D) (ha : a ∈ P.domains q.variable.val) : ScopedInstance (Fin n) D :=
  (propagatedProjection P hP q.1.1 q.1.2.val.partition).pinnedFiberInstance
    (propagatedFamily P hP q.1.1 q.1.2.val.partition) q.2 a ha

theorem IrreducibilityQuery.fiber_domains_card_lt {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (a : D) (ha : a ∈ P.domains q.variable.val) (y : irreducibilityScope P hP q.1) :
    ((q.fiberInstance a ha).domains y.val).card < (P.domains y.val).card :=
  propagatedFiber_domains_smaller P hP q.1.1 q.1.2.val.partition q.1.2.val.two_le q.2 y a ha

theorem IrreducibilityQuery.fiber_maxDomainSize_lt {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (a : D) (ha : a ∈ P.domains q.variable.val) : (q.fiberInstance a ha).maxDomainSize < P.maxDomainSize := by
  have htwo := q.1.2.val.two_le
  have hsmall := q.1.2.val.block_card_lt (⟨0, by omega⟩ : Fin q.1.2.val.number)
  have hpos : 0 < (P.domains q.1.1.val).card := lt_of_le_of_lt (Nat.zero_le _) hsmall
  have hmax : 0 < P.maxDomainSize := hpos.trans_le
    (Finset.le_sup (f := fun x => (P.domains x).card) q.1.1.property)
  apply (Finset.sup_lt_iff hmax).mpr
  intro y hy
  have hyQ : y ∈ irreducibilityScope P hP q.1 := hy
  have hyP : y ∈ P.vars := (Finset.mem_inter.mp hyQ).1
  exact (q.fiber_domains_card_lt a ha ⟨y, hyQ⟩).trans_le
    (Finset.le_sup (f := fun x => (P.domains x).card) hyP)

/-- The concrete oracle premise follows from the usual strong-induction
hypothesis at strictly smaller maximum domain size; no final solver principle
is introduced. -/
theorem irreducibilityOracleCorrect_of_smaller (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (solve : ScopedInstance (Fin n) D → Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D, Q.maxDomainSize < P.maxDomainSize →
      (solve Q = true ↔ ∃ φ, φ ∈ Q.Solutions)) : IrreducibilityOracleCorrect domain w P hP solve := by
  intro r x a ha
  let q : IrreducibilityQuery domain w P hP := ⟨r, x⟩
  exact hIH (q.fiberInstance a ha) (q.fiber_maxDomainSize_lt a ha)

end ImpDichotomy.CSP
