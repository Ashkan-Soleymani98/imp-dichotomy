import ImpDichotomy.CSP.IrreducibilityBounds
import ImpDichotomy.CSP.IrreducibilityAlgebra

/-!
# Algebraically valid strictly smaller recursive irreducibility inputs

Every propagated block is the image of a closed root class along an actual
preserved path relation. Thus its fiber restrictions, the pinned singleton,
and all projected constraint tables retain the same idempotent operation.
The oracle premise is consequently discharged by a strong-induction
hypothesis restricted to genuine compatible inputs of smaller maximum domain
size, rather than requiring correctness on arbitrary unrelated instances.
-/

namespace ImpDichotomy.CSP

open Algebra CongruenceCodes

variable {n k m : ℕ} {D : Type} [DecidableEq D]

theorem propagatedPartition_block_isSubuniverse (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (w : (Fin m → D) → D) (hw : IsIdempotent w)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (root x : P.vars) (part : MaximalPartition w (P.domains root.val))
    (G : FinitePartition (P.domains x.val) part.number)
    (hG : propagatedPartitionState P hP root part.partition x.val = some G) (i : Fin part.number) :
    IsSubuniverse w (G.blocks i : Set D) := by
  classical
  obtain ⟨hx, path, hpath⟩ := propagatedPartitionState_pathWitnessed P hP root part.partition x.val G hG
  intro b hb
  have sources (r : Fin m) : ∃ a, a ∈ part.partition.blocks i ∧ path.Supports P.codedDomains a (b r) := by
    obtain ⟨a, hab⟩ := path.supports_exists_left (P.coded_oneConsistent_iff.mpr hP) (b r) (G.subset i (hb r))
    obtain ⟨j, hj⟩ := part.partition.cover a hab.endpoints.1
    have hij : i = j := G.unique_block (hb r) (hpath j a hj (b r) hab)
    exact ⟨a, hij.symm ▸ hj, hab⟩
  choose a ha hab using sources
  have hroot := part.block_isSubuniverse (hclosed root.val) hw i a ha
  have hoperation := path.supports_operation (P.codedLanguage_preserves htables)
    (fun q : P.vars => hclosed q.val) a b hab
  exact hpath i (w a) hroot (w b) hoperation

theorem IrreducibilityQuery.fiber_domains_isSubuniverse {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (hw : IsIdempotent w) (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (a : D) (ha : a ∈ P.domains q.variable.val) :
    ∀ z, IsSubuniverse w ((q.fiberInstance a ha).domains z : Set D) := by
  intro z
  let H := propagatedPartitionState P hP q.1.1 q.1.2.val.partition
  let Q := propagatedProjection P hP q.1.1 q.1.2.val.partition
  let F := propagatedFamily P hP q.1.1 q.1.2.val.partition
  change IsSubuniverse w (Q.pinnedFiberDomains F q.2 a ha z : Set D)
  unfold ScopedInstance.pinnedFiberDomains
  split_ifs with hz htarget
  · intro u hu
    have heq : u = fun _ => a := funext (fun i => Finset.mem_singleton.mp (hu i))
    rw [heq, hw a]
    exact Finset.mem_singleton_self a
  · let x : P.vars := ⟨z, (Finset.mem_inter.mp hz).1⟩
    have hF : H z = some (F ⟨z, hz⟩) := P.assignedFamily_state H ⟨z, hz⟩
    exact propagatedPartition_block_isSubuniverse P hP w hw hclosed htables q.1.1 x q.1.2.val
      (F ⟨z, hz⟩) hF _
  · exact hclosed z

theorem IrreducibilityQuery.fiber_tables_closed {domain : D ≃ Fin k} {w : (Fin m → D) → D}
    {P : ScopedInstance (Fin n) D} {hP : P.IsOneConsistent} (q : IrreducibilityQuery domain w P hP)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (a : D) (ha : a ∈ P.domains q.variable.val) :
    ∀ c ∈ (q.fiberInstance a ha).constraints, ∀ u : Fin m → c.scope → D,
      (∀ i, u i ∈ c.table) → (fun x => w (fun i => u i x)) ∈ c.table := by
  let Q := propagatedProjection P hP q.1.1 q.1.2.val.partition
  have hproj : Q.IsProjectedSubinstance P := P.project_isProjectedSubinstance _
  intro c' hc'
  obtain ⟨c, hc, A, rfl⟩ := hproj.2.2 c' hc'
  exact c.project_closed P.domains A (htables c hc) hclosed

theorem irreducibilityOracleCorrect_of_smaller_compatible (domain : D ≃ Fin k)
    (w : (Fin m → D) → D) (hw : IsIdempotent w) (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (solve : ScopedInstance (Fin n) D → Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D, Q.maxDomainSize < P.maxDomainSize →
      (∀ x, IsSubuniverse w (Q.domains x : Set D)) →
      (∀ c ∈ Q.constraints, ∀ a : Fin m → c.scope → D,
        (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table) →
      (solve Q = true ↔ ∃ φ, φ ∈ Q.Solutions)) : IrreducibilityOracleCorrect domain w P hP solve := by
  intro r x a ha
  let q : IrreducibilityQuery domain w P hP := ⟨r, x⟩
  exact hIH (q.fiberInstance a ha) (q.fiber_maxDomainSize_lt a ha)
    (q.fiber_domains_isSubuniverse hw hclosed htables a ha) (q.fiber_tables_closed hclosed htables a ha)

/-- The complete checker contract under the ordinary compatible smaller-input
induction hypothesis, including algebraic closure of every returned reduction. -/
theorem checkIrreducibility_correct_of_smaller_compatible (domain : D ≃ Fin k)
    (w : (Fin m → D) → D) (hw : IsIdempotent w) (P : ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (hcycle : P.IsCycleConsistent) (solve : ScopedInstance (Fin n) D → Bool)
    (hIH : ∀ Q : ScopedInstance (Fin n) D, Q.maxDomainSize < P.maxDomainSize →
      (∀ x, IsSubuniverse w (Q.domains x : Set D)) →
      (∀ c ∈ Q.constraints, ∀ a : Fin m → c.scope → D,
        (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table) →
      (solve Q = true ↔ ∃ φ, φ ∈ Q.Solutions)) :
    IrreducibilityCheckCorrect P (checkIrreducibility domain w P hP solve) ∧
      ∀ x values, checkIrreducibility domain w P hP solve = .reduce x values →
        IsSubuniverse w (values : Set D) := by
  have hlocal := irreducibilityOracleCorrect_of_smaller_compatible domain w hw P hP hclosed htables solve hIH
  exact ⟨checkIrreducibility_correct domain w P hP hclosed htables hcycle solve hlocal,
    fun x values h => checkIrreducibility_reduce_isSubuniverse domain w P hP solve hlocal hclosed htables x values h⟩

end ImpDichotomy.CSP
