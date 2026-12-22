import ImpDichotomy.CSP.DoubleCopyScan

/-! # Distinct physical arguments in every actual double-copy constraint -/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

private theorem two_name_injective {V : Type} (u v : V) (hne : u ≠ v) :
    Function.Injective (![u, v] : Fin 2 → V) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne hij).elim
  · exact (hne hij.symm).elim
  · rfl

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem system_scope_injective (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ∀ j, Function.Injective ((system F root hk hcycle tables).constraint j).scope := by
  intro j
  have hc := List.get_mem (constraints F root hk hcycle tables) j
  change ((system F root hk hcycle tables).constraint j) ∈ constraints F root hk hcycle tables at hc
  generalize heq : (system F root hk hcycle tables).constraint j = c at hc ⊢
  simp only [constraints, List.mem_append, or_assoc] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    intro i i' hii'
    apply hinj r
    have h := congrArg (parent F root) hii'
    exact (parent_renameFor F root r _).symm.trans (h.trans (parent_renameFor F root r _))
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    intro i i' hii'
    apply hinj ((F.componentList root).get r)
    have h := congrArg (parent F root) hii'
    exact (parent_rename F root 0 _).symm.trans (h.trans (parent_rename F root 0 _))
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    apply two_name_injective
    rw [rename_selected F root 0 ((F.outsideRecords root).get r).1]
    intro h
    cases h
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    apply two_name_injective
    rw [rename_selected F root 1 ((F.outsideRecords root).get r).1]
    intro h
    cases h
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    apply two_name_injective
    rw [rename_selected F root 1 ((F.outsideRecords root).get r).1]
    intro h
    cases h
  · obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hc
    apply two_name_injective
    rw [rename_selected F root 0 entry.1]
    intro h
    cases h

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
