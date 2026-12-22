import ImpDichotomy.ThresholdLanguages
import ImpDichotomy.Algebra.CommutativeTaylor

/-! # Actual Taylor covers of all proper keep-or-erase endomorphisms -/

namespace ImpDichotomy.PrescribedThreshold

set_option maxHeartbeats 1000000

open Algorithm.NumberedSingletons
open scoped Classical

noncomputable def subdomain (k : ℕ) (A : Finset (Fin k)) : Finset (Domain k) :=
  Finset.univ.filter (fun a => a=0 ∨ ∃ i∈A, a=i.succ)

@[simp] theorem mem_subdomain (k : ℕ) (A : Finset (Fin k)) (a : Domain k) :
    a∈subdomain k A ↔ a=0 ∨ ∃ i∈A, a=i.succ := by simp [subdomain]

theorem zero_mem_subdomain (k : ℕ) (A : Finset (Fin k)) : (0 : Domain k)∈subdomain k A :=
  (mem_subdomain k A 0).mpr (Or.inl rfl)

theorem subdomain_omits (k : ℕ) (A : Finset (Fin k)) (j : Fin k) (hj : j∉A) :
    j.succ∉subdomain k A := by
  intro h
  rcases (mem_subdomain k A j.succ).mp h with hz | ⟨i,hi,heq⟩
  · have hval := congrArg Fin.val hz
    simp at hval
  · exact hj ((Fin.succ_inj.mp heq).symm ▸ hi)

theorem keep_mem_subdomain (k : ℕ) (A : Finset (Fin k)) (a : Domain k) :
    keep k A a∈subdomain k A := by
  apply (mem_subdomain k A _).mpr
  cases a using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i =>
    by_cases hi : i∈A
    · exact Or.inr ⟨i,hi,by simp [hi]⟩
    · exact Or.inl (by simp [hi])

theorem clause_universal_on_subdomain (k : ℕ) (A : Finset (Fin k)) (hA : A≠Finset.univ)
    (b : Fin 3 → Fin 2) (a : Fin (k+3) → subdomain k A) :
    (fun i => (a i).val)∈table k (.inr b) := by
  obtain ⟨j,hj⟩ : ∃ j : Fin k,j∉A := by
    by_contra hn
    apply hA
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    by_contra hj
    exact hn ⟨j,hj⟩
  apply (mem_clause k b _).mpr
  left
  intro hguard
  exact subdomain_omits k A j hj ((hguard j) ▸ (a (j.castAdd 3)).property)

theorem minimum_preserves_induced (k : ℕ) (A : Finset (Fin k)) (hA : A≠Finset.univ) :
    Preserves ((language k).induced (subdomain k A)) (binaryMinimum (D := subdomain k A)) := by
  have hnamed (s : Symbol k) (rows : Fin 2 → Fin (arity k s) → subdomain k A)
      (hrows : ∀ j,(fun l => (rows j l).val)∈table k s) :
      (fun l => (binaryMinimum (fun j => rows j l)).val)∈table k s := by
    cases s with
    | inl i =>
      have h0 := (mem_unary k i _).mp (hrows 0)
      have h1 := (mem_unary k i _).mp (hrows 1)
      apply (mem_unary k i _).mpr
      change (min (rows 0 (0 : Fin 1)) (rows 1 (0 : Fin 1))).val=0 ∨
        (min (rows 0 (0 : Fin 1)) (rows 1 (0 : Fin 1))).val=i.succ
      by_cases h : rows 0 (0 : Fin 1)≤rows 1 (0 : Fin 1)
      · simpa only [min_eq_left h] using h0
      · simpa only [min_eq_right (le_of_not_ge h)] using h1
    | inr b => exact clause_universal_on_subdomain k A hA b _
  intro r rows hrows
  apply (Reduction.mem_induced_table (language k) (subdomain k A) r _).mpr
  exact hnamed ((Fintype.equivFin (Symbol k)).symm r) rows
    (fun j => (Reduction.mem_induced_table (language k) (subdomain k A) r _).mp (hrows j))

theorem subdomain_isTaylor (k : ℕ) (A : Finset (Fin k)) (hA : A≠Finset.univ) :
    IsTaylorSubdomain (language k) (subdomain k A) :=
  ⟨⟨0,zero_mem_subdomain k A⟩,2,by decide,binaryMinimum,
    minimum_preserves_induced k A hA,isTaylor_binaryMinimum⟩

theorem proper_keep_covered (k : ℕ) (A : Finset (Fin k)) (hA : A≠Finset.univ) :
    Covered (language k) (keepEndomorphism k A) :=
  ⟨subdomain k A,subdomain_isTaylor k A hA,keep_mem_subdomain k A⟩

end ImpDichotomy.PrescribedThreshold
