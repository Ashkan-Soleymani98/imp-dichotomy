import ImpDichotomy.CSP.DoubleCopyThirdLift

/-!
# The actual finite cover-replacement scan in Zhuk 9.13, Case 2

At stage `n`, exactly the copied component constraints with index below
`n` use their actual least covers.  The original count and variable names
are fixed.  Either the fully covered auxiliary instance is unsatisfiable,
which already implies actual T3 is unsatisfiable, or there is a first
literal one-table replacement changing unsatisfiability to satisfiability.
This is a finite mathematical scan, not a claimed efficient CSP solver.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def prefixTables (root : Fin m) (n : ℕ) : Tables F root :=
  coveredTables F root (fun j => decide (j.val < n))

noncomputable def prefixSystem (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) (n : ℕ) :=
  system F root hk hcycle (prefixTables F root n)

omit [Fintype X] [DecidableEq X] in
theorem prefixTables_zero (root : Fin m) : prefixTables F root 0 = initialTables F root := by
  funext j
  simp only [prefixTables, coveredTables, Nat.not_lt_zero, decide_false, Bool.false_eq_true, if_false,
    initialTables]

omit [Fintype X] [DecidableEq X] in
theorem prefixTables_end (root : Fin m) :
    prefixTables F root (F.componentList root).length = finalTables F root := by
  funext j
  simp only [prefixTables, coveredTables, j.isLt, decide_true, if_true, finalTables]

omit [Fintype X] [DecidableEq X] in
theorem prefixTables_selected_original (root : Fin m) (r : Fin (F.componentList root).length) :
    prefixTables F root r.val r = (P.constraint ((F.componentList root).get r)).relation := by
  simp only [prefixTables, coveredTables, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false]

omit [Fintype X] [DecidableEq X] in
theorem prefixTables_selected_cover (root : Fin m) (r : Fin (F.componentList root).length) :
    prefixTables F root (r.val + 1) r = F.constraintCover ((F.componentList root).get r) := by
  simp only [prefixTables, coveredTables, Nat.lt_succ_self, decide_true, if_true]

omit [Fintype X] [DecidableEq X] in
theorem prefixTables_other_unchanged (root : Fin m) (r s : Fin (F.componentList root).length)
    (hs : s ≠ r) : prefixTables F root r.val s = prefixTables F root (r.val + 1) s := by
  have hne : s.val ≠ r.val := fun h => hs (Fin.ext h)
  by_cases hlt : s.val < r.val
  · have hlt' : s.val < r.val + 1 := by omega
    simp only [prefixTables, coveredTables, hlt, hlt', decide_true, if_true]
  · have hlt' : ¬s.val < r.val + 1 := by omega
    simp only [prefixTables, coveredTables, hlt, hlt', decide_false, Bool.false_eq_true, if_false]

theorem prefixSystem_compatible (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) (n : ℕ) :
    ∀ j, ((prefixSystem F root hk hcycle n).constraint j).Compatible (fun z => w (parent F root z)) :=
  coveredSystem_compatible F root hk hcycle _

theorem prefixSystem_expanded (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) (n : ℕ)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ExpandedCovering P (parent F root) (prefixSystem F root hk hcycle n) :=
  coveredSystem_expanded F root hk hcycle _ hinj

theorem exists_first_satisfiable_replacement (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (domains : ∀ x, Set (A x))
    (hunsat : P.restrictedSolutions domains = ∅)
    (hfinal : ((system F root hk hcycle (finalTables F root)).restrictedSolutions
      (fun z => domains (parent F root z))).Nonempty) :
    ∃ r : Fin (F.componentList root).length,
      (prefixSystem F root hk hcycle r.val).restrictedSolutions (fun z => domains (parent F root z)) = ∅ ∧
      ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
        (fun z => domains (parent F root z))).Nonempty := by
  classical
  let sat : ℕ → Prop := fun n => ((prefixSystem F root hk hcycle n).restrictedSolutions
    (fun z => domains (parent F root z))).Nonempty
  have hlast : sat (F.componentList root).length := by
    change ((system F root hk hcycle (prefixTables F root (F.componentList root).length)).restrictedSolutions
      (fun z => domains (parent F root z))).Nonempty
    rw [prefixTables_end]
    exact hfinal
  have hex : ∃ n, sat n := ⟨_, hlast⟩
  let n := Nat.find hex
  have hn : sat n := Nat.find_spec hex
  have hle : n ≤ (F.componentList root).length := Nat.find_min' hex hlast
  have hpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    obtain ⟨a, ha⟩ := hn
    have hempty : (prefixSystem F root hk hcycle 0).restrictedSolutions
        (fun z => domains (parent F root z)) = ∅ := by
      change (system F root hk hcycle (prefixTables F root 0)).restrictedSolutions _ = ∅
      rw [prefixTables_zero]
      exact initial_unsatisfiable F root hk hcycle domains hunsat
    change a ∈ (prefixSystem F root hk hcycle n).restrictedSolutions _ at ha
    rw [hn0, hempty] at ha
    exact ha
  let r : Fin (F.componentList root).length := ⟨n - 1, by omega⟩
  refine ⟨r, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hlt : n - 1 < n := by omega
    exact Nat.find_min hex hlt ⟨a, ha⟩
  · have heq : r.val + 1 = n := by simp only [r]; omega
    change sat (r.val + 1)
    rw [heq]
    exact hn

theorem third_unsatisfiable_or_first_replacement (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (domains : ∀ x, Set (A x))
    (hunsat : P.restrictedSolutions domains = ∅) :
    (F.thirdCoverSystem root hk hcycle).restrictedSolutions
        (fun y => domains (ComponentCopy.parent (F.componentMinVariables root) y)) = ∅ ∨
      ∃ r : Fin (F.componentList root).length,
        (prefixSystem F root hk hcycle r.val).restrictedSolutions (fun z => domains (parent F root z)) = ∅ ∧
        ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
          (fun z => domains (parent F root z))).Nonempty := by
  classical
  by_cases hfinal : ((system F root hk hcycle (finalTables F root)).restrictedSolutions
      (fun z => domains (parent F root z))).Nonempty
  · exact Or.inr (exists_first_satisfiable_replacement F root hk hcycle domains hunsat hfinal)
  · apply Or.inl
    apply third_unsatisfiable_of_final_unsatisfiable F root hk hcycle domains
    exact Set.not_nonempty_iff_eq_empty.mp hfinal

theorem first_replacement_has_min_argument (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (domains : ∀ x, Set (A x))
    (r : Fin (F.componentList root).length)
    (hbefore : (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => domains (parent F root z)) = ∅)
    (hafter : ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
      (fun z => domains (parent F root z))).Nonempty) :
    ∃ i : (P.constraint ((F.componentList root).get r)).Index,
      (P.constraint ((F.componentList root).get r)).scope i ∈ F.componentMinVariables root := by
  classical
  by_contra hnone
  push_neg at hnone
  obtain ⟨a, ha⟩ := hafter
  have hall := (ConstraintList.solutions_iff
    (constraints F root hk hcycle (prefixTables F root (r.val + 1))) a).mp ha.1
  have hsol : a ∈ (prefixSystem F root hk hcycle r.val).restrictedSolutions
      (fun z => domains (parent F root z)) := by
    refine ⟨?_, ha.2⟩
    apply solution_of_families F root hk hcycle (prefixTables F root r.val) a
    · intro j
      exact hall _ (original_mem F root hk hcycle (prefixTables F root (r.val + 1)) j)
    · intro j
      apply (copied_satisfies_iff F root (prefixTables F root r.val) j a).mpr
      by_cases hj : j = r
      · subst j
        rw [prefixTables_selected_original]
        have hold := (original_satisfies_iff F root ((F.componentList root).get r) a).mp
          (hall _ (original_mem F root hk hcycle (prefixTables F root (r.val + 1))
            ((F.componentList root).get r)))
        rw [if_pos (List.get_mem _ _)] at hold
        have hrow : (fun i => read F root 0 a ((P.constraint ((F.componentList root).get r)).scope i)) =
            fun i => oldRead F root a ((P.constraint ((F.componentList root).get r)).scope i) := by
          funext i
          exact read_other F root 0 a (hnone i)
        exact hrow.symm ▸ hold
      · rw [prefixTables_other_unchanged F root r j hj]
        exact (copied_satisfies_iff F root (prefixTables F root (r.val + 1)) j a).mp
          (hall _ (copied_mem F root hk hcycle (prefixTables F root (r.val + 1)) j))
    · intro side j
      exact hall _ (coupling_mem F root hk hcycle (prefixTables F root (r.val + 1)) side j)
    · intro j
      exact hall _ (cover_mem F root hk hcycle (prefixTables F root (r.val + 1)) j)
    · intro entry he
      exact hall _ (optimal_mem F root hk hcycle (prefixTables F root (r.val + 1)) entry he)
  rw [hbefore] at hsol
  exact hsol

theorem third_unsatisfiable_or_pointed_first_replacement (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (domains : ∀ x, Set (A x))
    (hunsat : P.restrictedSolutions domains = ∅) :
    (F.thirdCoverSystem root hk hcycle).restrictedSolutions
        (fun y => domains (ComponentCopy.parent (F.componentMinVariables root) y)) = ∅ ∨
      ∃ r : Fin (F.componentList root).length,
        ∃ i : (P.constraint ((F.componentList root).get r)).Index,
          (P.constraint ((F.componentList root).get r)).scope i ∈ F.componentMinVariables root ∧
          (prefixSystem F root hk hcycle r.val).restrictedSolutions (fun z => domains (parent F root z)) = ∅ ∧
          ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
            (fun z => domains (parent F root z))).Nonempty := by
  rcases third_unsatisfiable_or_first_replacement F root hk hcycle domains hunsat with h | ⟨r, hb, ha⟩
  · exact Or.inl h
  · obtain ⟨i, hi⟩ := first_replacement_has_min_argument F root hk hcycle domains r hb ha
    exact Or.inr ⟨r, i, hi, hb, ha⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
