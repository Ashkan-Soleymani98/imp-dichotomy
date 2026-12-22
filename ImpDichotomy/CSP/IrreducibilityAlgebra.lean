import ImpDichotomy.CSP.CheckIrreducibility

/-!
# Algebraic closure of actual irreducibility reductions

Possible-value tables are exact coordinate projections of actual projected
solution relations. Combining solution witnesses pointwise by the preserving
operation proves closure of every table and hence of every `.reduce` result.
The proof uses only the concrete smaller-fiber recursive correctness premise,
not a full CSP solver theorem. Idempotence is not needed for this projection
closure statement; an idempotent special WNU is retained in particular.
-/

namespace ImpDichotomy.CSP

open Algorithm Algebra CongruenceCodes

variable {n k m : ℕ} {D : Type} [DecidableEq D]

omit [DecidableEq D] in
theorem ScopedInstance.solutions_operation (P : ScopedInstance (Fin n) D)
    (w : (Fin m → D) → D) (hclosed : ∀ x : P.vars, IsSubuniverse w (P.domains x.val : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (u : Fin m → P.vars → D) (hu : ∀ i, u i ∈ P.Solutions) :
    (fun x => w (fun i => u i x)) ∈ P.Solutions := by
  constructor
  · intro x
    exact hclosed x _ (fun i => (hu i).1 x)
  · intro c hc
    exact htables c hc (fun i x => u i ⟨x.val, P.scopes_subset c hc x.property⟩) (fun i => (hu i).2 c hc)

theorem ScopedInstance.projected_solutions_operation (Q P : ScopedInstance (Fin n) D)
    (hproj : Q.IsProjectedSubinstance P) (w : (Fin m → D) → D)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (u : Fin m → Q.vars → D) (hu : ∀ i, u i ∈ Q.Solutions) :
    (fun x => w (fun i => u i x)) ∈ Q.Solutions := by
  apply Q.solutions_operation w
  · intro x
    rw [hproj.2.1 x.val x.property]
    exact hclosed x.val
  · intro c' hc'
    obtain ⟨c, hc, A, rfl⟩ := hproj.2.2 c' hc'
    exact c.project_closed P.domains A (htables c hc) hclosed
  · exact hu

theorem IrreducibilityQuery.values_isSubuniverse {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (solve : ScopedInstance (Fin n) D → Bool) (hIH : IrreducibilityOracleCorrect domain w P hP solve)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table) :
    IsSubuniverse w (q.values solve : Set D) := by
  classical
  intro a ha
  let Q := propagatedProjection P hP q.1.1 q.1.2.val.partition
  have hwitness (i : Fin m) : ∃ φ ∈ Q.Solutions, φ q.2 = a i :=
    (propagatedPossibleValues_mem_iff P hP q.1.1 q.1.2.val.partition q.2 solve (hIH q.1) (a i)).mp (ha i)
  choose u hu hvalue using hwitness
  have hQ : Q.IsProjectedSubinstance P := P.project_isProjectedSubinstance _
  have hsolution := Q.projected_solutions_operation P hQ w hclosed htables u hu
  apply (propagatedPossibleValues_mem_iff P hP q.1.1 q.1.2.val.partition q.2 solve (hIH q.1) (w a)).mpr
  exact ⟨_, hsolution, congrArg w (funext hvalue)⟩

theorem checkIrreducibility_reduce_origin (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (solve : ScopedInstance (Fin n) D → Bool)
    (x : P.vars) (values : Finset D) (h : checkIrreducibility domain w P hP solve = .reduce x values) :
    ∃ q : IrreducibilityQuery domain w P hP, q.variable = x ∧ q.values solve = values := by
  unfold checkIrreducibility at h
  by_cases hf : P.constraintsFeasibleCheck = false
  · simp only [if_pos hf] at h
    cases h
  · simp only [if_neg hf] at h
    cases he : (finiteScopeEnumeration P.vars).find? (fun x => P.domains x.val = ∅) with
    | some y => simp only [he] at h; cases h
    | none =>
        simp only [he] at h
        cases ht : (irreducibilityValueTables domain w P hP solve).find?
            (fun row => row.2 ≠ P.domains row.1.val) with
        | none => simp only [ht] at h; cases h
        | some row =>
            simp only [ht] at h
            by_cases hempty : row.2 = ∅
            · simp only [if_pos hempty] at h
              cases h
            · simp only [if_neg hempty] at h
              cases h
              have hm : row ∈ irreducibilityValueTables domain w P hP solve := List.mem_of_find?_eq_some ht
              change row ∈ (irreducibilityQueries domain w P hP).map (fun q => (q.variable, q.values solve)) at hm
              obtain ⟨q, hq, hrow⟩ := List.mem_map.mp hm
              exact ⟨q, congrArg Prod.fst hrow, congrArg Prod.snd hrow⟩

theorem checkIrreducibility_reduce_isSubuniverse (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent) (solve : ScopedInstance (Fin n) D → Bool)
    (hIH : IrreducibilityOracleCorrect domain w P hP solve)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (x : P.vars) (values : Finset D) (h : checkIrreducibility domain w P hP solve = .reduce x values) :
    IsSubuniverse w (values : Set D) := by
  obtain ⟨q, hx, hvalues⟩ := checkIrreducibility_reduce_origin domain w P hP solve x values h
  rw [← hvalues]
  exact q.values_isSubuniverse solve hIH hclosed htables

end ImpDichotomy.CSP
