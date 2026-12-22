import ImpDichotomy.CSP.CongruenceCodes

/-!
# Executable maximal-congruence enumeration

An explicit domain equivalence enumerates all `2^(k*k)` Boolean relation
tables. Finite validity/properness/maximality tests retain exactly the codes
of maximal proper congruences of the actual current subalgebra. No abstract
finite enumeration or chosen congruence is supplied to the algorithm.
-/

namespace ImpDichotomy.CSP.CongruenceCodes

open Algebra Algorithm

variable {D : Type} {k m : ℕ}

def allCodes (domain : D ≃ Fin k) : List (Code D) :=
  (localTuples (localTuples [false, true] k) k).map (fun f a b => f (domain a) (domain b))

theorem allCodes_complete (domain : D ≃ Fin k) (r : Code D) : r ∈ allCodes domain := by
  apply List.mem_map.mpr
  refine ⟨fun i j => r (domain.symm i) (domain.symm j), ?_, ?_⟩
  · apply localTuples_complete
    · intro f
      apply localTuples_complete
      intro b
      cases b <;> simp
  · funext a b
    simp only [Equiv.symm_apply_apply]

theorem allCodes_length (domain : D ≃ Fin k) : (allCodes domain).length = 2 ^ (k * k) := by
  simp only [allCodes, List.length_map, localTuples_length, List.length_cons, List.length_nil]
  rw [← pow_mul]

def maximalCodes (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D) : List (Code D) := by
  letI := indexedDomainFintype domain
  letI := indexedDomainDecidableEq domain
  exact (allCodes domain).filter (maximalProperCheck w A)

theorem mem_maximalCodes_iff (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (A : Finset D) (r : Code D) : r ∈ maximalCodes domain w A ↔ MaximalProper w A r := by
  letI := indexedDomainFintype domain
  letI := indexedDomainDecidableEq domain
  simp only [maximalCodes, List.mem_filter, maximalProperCheck_iff]
  exact and_iff_right (allCodes_complete domain r)

theorem maximalCodes_length_le (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D) :
    (maximalCodes domain w A).length ≤ 2 ^ (k * k) := by
  letI := indexedDomainFintype domain
  letI := indexedDomainDecidableEq domain
  exact (List.length_filter_le _ _).trans_eq (allCodes_length domain)

def checkedCongruences (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) : List (OperationCongruence (restrictedOperation hA)) :=
  (maximalCodes domain w A).attach.map (fun r =>
    congruence w A hA r.val ((mem_maximalCodes_iff domain w A r.val).mp r.property).1)

theorem checkedCongruences_sound (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) (c : OperationCongruence (restrictedOperation hA))
    (hc : c ∈ checkedCongruences domain w A hA) : c.IsMaximalProper := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
  exact (maximalProper_iff_congruence w A hA r.val _).mp
    ((mem_maximalCodes_iff domain w A r.val).mp r.property)

theorem checkedCongruences_complete (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) (c : OperationCongruence (restrictedOperation hA))
    (hc : c.IsMaximalProper) : c ∈ checkedCongruences domain w A hA := by
  obtain ⟨r, hr, heq⟩ := exists_code w A hA c
  have hmax : MaximalProper w A r := (maximalProper_iff_congruence w A hA r hr).mpr (heq.symm ▸ hc)
  have hmem := (mem_maximalCodes_iff domain w A r).mpr hmax
  apply List.mem_map.mpr
  refine ⟨⟨r, hmem⟩, List.mem_attach _ _, ?_⟩
  exact heq

theorem mem_checkedCongruences_iff (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) (c : OperationCongruence (restrictedOperation hA)) :
    c ∈ checkedCongruences domain w A hA ↔ c.IsMaximalProper :=
  ⟨checkedCongruences_sound domain w A hA c, checkedCongruences_complete domain w A hA c⟩

theorem checkedCongruences_length_le (domain : D ≃ Fin k) (w : (Fin m → D) → D) (A : Finset D)
    (hA : IsSubuniverse w (A : Set D)) : (checkedCongruences domain w A hA).length ≤ 2 ^ (k * k) := by
  simpa only [checkedCongruences, List.length_map, List.length_attach] using maximalCodes_length_le domain w A

end ImpDichotomy.CSP.CongruenceCodes
