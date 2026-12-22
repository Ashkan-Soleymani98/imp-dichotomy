import ImpDichotomy.CSP.IrreducibilityCompleteness

/-!
# The actual finite irreducibility checker

The program enumerates current roots and the checked maximal-congruence
partitions, constructs their actual propagated projections, caches each finite
possible-value table, and returns the first proper domain restriction. It
explicitly rejects infeasible constraints and empty current domains. Correctness
uses the already verified cycle-consistent input and only concrete recursive
correctness on the strictly smaller fiber instances displayed by its queries.
-/

namespace ImpDichotomy.CSP

open Algorithm Algebra CongruenceCodes

variable {n k m : ℕ} {D : Type} [DecidableEq D]

abbrev IrreducibilityRoot (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) :=
  (root : P.vars) × {p : MaximalPartition w (P.domains root.val) //
    p ∈ maximalRootPartitions domain w (P.domains root.val)}

def irreducibilityRoots (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) : List (IrreducibilityRoot domain w P) :=
  (finiteScopeEnumeration P.vars).flatMap (fun root =>
    (maximalRootPartitions domain w (P.domains root.val)).attach.map (fun part => ⟨root, part⟩))

theorem irreducibilityRoots_complete (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (r : IrreducibilityRoot domain w P) :
    r ∈ irreducibilityRoots domain w P :=
  List.mem_flatMap.mpr ⟨r.1, finiteScopeEnumeration_complete P.vars r.1,
    List.mem_map.mpr ⟨r.2, List.mem_attach _ _, rfl⟩⟩

def irreducibilityScope {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (r : IrreducibilityRoot domain w P) : Finset (Fin n) :=
  (propagatedProjection P hP r.1 r.2.val.partition).vars

abbrev IrreducibilityQuery (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) :=
  (r : IrreducibilityRoot domain w P) × irreducibilityScope P hP r

def irreducibilityQueries (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) : List (IrreducibilityQuery domain w P hP) :=
  (irreducibilityRoots domain w P).flatMap (fun r =>
    (finiteScopeEnumeration (n := n) (irreducibilityScope P hP r)).map
      (fun x => (⟨r, x⟩ : IrreducibilityQuery domain w P hP)))

theorem irreducibilityQueries_complete (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (q : IrreducibilityQuery domain w P hP) :
    q ∈ irreducibilityQueries domain w P hP :=
  List.mem_flatMap.mpr ⟨q.1, irreducibilityRoots_complete domain w P q.1,
    List.mem_map.mpr ⟨q.2, finiteScopeEnumeration_complete _ q.2, rfl⟩⟩

def IrreducibilityQuery.variable {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP) : P.vars :=
  ⟨q.2.val, (Finset.mem_inter.mp q.2.property).1⟩

def IrreducibilityQuery.values {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (solve : ScopedInstance (Fin n) D → Bool) : Finset D :=
  propagatedPossibleValues P hP q.1.1 q.1.2.val.partition q.2 solve

def IrreducibilityOracleCorrect (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (solve : ScopedInstance (Fin n) D → Bool) : Prop :=
  ∀ r : IrreducibilityRoot domain w P,
    PropagatedFiberOracleCorrect P hP r.1 r.2.val.partition solve

def irreducibilityValueTables (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (solve : ScopedInstance (Fin n) D → Bool) : List (P.vars × Finset D) :=
  (irreducibilityQueries domain w P hP).map (fun q => (q.variable, q.values solve))

theorem IrreducibilityQuery.values_subset {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (solve : ScopedInstance (Fin n) D → Bool) : q.values solve ⊆ P.domains q.variable.val := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  exact b.property

theorem IrreducibilityQuery.values_preserves {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (solve : ScopedInstance (Fin n) D → Bool) (hIH : IrreducibilityOracleCorrect domain w P hP solve)
    {φ : P.vars → D} (hφ : φ ∈ P.Solutions) : φ q.variable ∈ q.values solve :=
  propagatedPossibleValues_preserves_solutions P hP q.1.1 q.1.2.val.partition q.2 solve (hIH q.1) hφ

theorem IrreducibilityQuery.empty_unsatisfiable {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (solve : ScopedInstance (Fin n) D → Bool) (hIH : IrreducibilityOracleCorrect domain w P hP solve)
    (h : q.values solve = ∅) : ¬ ∃ φ, φ ∈ P.Solutions :=
  propagatedPossibleValues_empty_unsatisfiable P hP q.1.1 q.1.2.val.partition q.2 solve (hIH q.1) h

theorem ScopedInstance.constraintsFeasible_of_solution (P : ScopedInstance (Fin n) D)
    {φ : P.vars → D} (hφ : φ ∈ P.Solutions) : P.ConstraintsFeasible := by
  intro c hc
  exact ⟨_, (c.mem_admissibleTable P.domains _).mpr ⟨hφ.2 c hc, fun x => hφ.1 _⟩⟩

def IrreducibilityCheckCorrect (P : ScopedInstance (Fin n) D) : CycleCheckResult P.vars D → Prop
  | .ok => P.IsIrreducible
  | .noSolution => ¬ ∃ φ, φ ∈ P.Solutions
  | .reduce x values => values.Nonempty ∧ values ⊂ P.domains x.val ∧
      ∀ φ ∈ P.Solutions, φ x ∈ values

def checkIrreducibility (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (solve : ScopedInstance (Fin n) D → Bool) : CycleCheckResult P.vars D :=
  if P.constraintsFeasibleCheck = false then .noSolution else
    match (finiteScopeEnumeration P.vars).find? (fun x => P.domains x.val = ∅) with
    | some _ => .noSolution
    | none =>
        let tables := irreducibilityValueTables domain w P hP solve
        match tables.find? (fun row => row.2 ≠ P.domains row.1.val) with
        | none => .ok
        | some row => if row.2 = ∅ then .noSolution else .reduce row.1 row.2

theorem checkIrreducibility_correct (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (hcycle : P.IsCycleConsistent) (solve : ScopedInstance (Fin n) D → Bool)
    (hIH : IrreducibilityOracleCorrect domain w P hP solve) :
    IrreducibilityCheckCorrect P (checkIrreducibility domain w P hP solve) := by
  unfold checkIrreducibility
  by_cases hf : P.constraintsFeasibleCheck = false
  · simp only [if_pos hf]
    rintro ⟨φ, hφ⟩
    have htrue := P.constraintsFeasibleCheck_iff.mpr (P.constraintsFeasible_of_solution hφ)
    rw [hf] at htrue
    contradiction
  · simp only [if_neg hf]
    have hfeasible : P.ConstraintsFeasible := P.constraintsFeasibleCheck_iff.mp (Bool.eq_true_of_not_eq_false hf)
    cases he : (finiteScopeEnumeration P.vars).find? (fun x => P.domains x.val = ∅) with
    | some x =>
        rintro ⟨φ, hφ⟩
        have hx : P.domains x.val = ∅ := by simpa using List.find?_some he
        have hm := hφ.1 x
        rw [hx] at hm
        exact Finset.notMem_empty _ hm
    | none =>
        have hdomains : ∀ x ∈ P.vars, (P.domains x).Nonempty := by
          intro x hx
          have h := List.find?_eq_none.mp he ⟨x, hx⟩ (finiteScopeEnumeration_complete _ ⟨x, hx⟩)
          exact Finset.nonempty_iff_ne_empty.mpr (by simpa using h)
        cases ht : (irreducibilityValueTables domain w P hP solve).find?
            (fun row => row.2 ≠ P.domains row.1.val) with
        | none =>
            apply irreducible_of_all_maximal_projections_subdirect domain w P hclosed htables hcycle hfeasible hdomains
            intro root part hpart
            let r : IrreducibilityRoot domain w P := ⟨root, ⟨part, hpart⟩⟩
            apply propagatedProjection_subdirect_of_full P hP root part.partition solve (hIH r)
            intro x
            let q : IrreducibilityQuery domain w P hP := ⟨r, x⟩
            have hmem : (q.variable, q.values solve) ∈ irreducibilityValueTables domain w P hP solve :=
              List.mem_map.mpr ⟨q, irreducibilityQueries_complete domain w P hP q, rfl⟩
            have h := List.find?_eq_none.mp ht _ hmem
            simpa only [decide_eq_true_eq, not_not] using h
        | some row =>
            have hmem : row ∈ irreducibilityValueTables domain w P hP solve := List.mem_of_find?_eq_some ht
            change row ∈ (irreducibilityQueries domain w P hP).map (fun q => (q.variable, q.values solve)) at hmem
            obtain ⟨q, hq, hrow⟩ := List.mem_map.mp hmem
            have hne : row.2 ≠ P.domains row.1.val := by simpa using List.find?_some ht
            by_cases hempty : row.2 = ∅
            · simp only [if_pos hempty]
              apply q.empty_unsatisfiable solve hIH
              exact (congrArg Prod.snd hrow).trans hempty
            · simp only [if_neg hempty]
              refine ⟨Finset.nonempty_iff_ne_empty.mpr hempty, ?_, ?_⟩
              · apply Finset.ssubset_iff_subset_ne.mpr
                refine ⟨?_, hne⟩
                rw [← hrow]
                exact q.values_subset solve
              · intro φ hφ
                rw [← hrow]
                exact q.values_preserves solve hIH hφ

end ImpDichotomy.CSP
