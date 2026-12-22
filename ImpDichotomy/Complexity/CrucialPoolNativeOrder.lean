import ImpDichotomy.Complexity.CrucialMaskedInstances
import ImpDichotomy.Complexity.ScopedNativeWeakening

/-!
# The actual pool comparator is the native scope-aware weakening order

The machine order points from stronger to weaker. Native predicates are
formed on the unchanged declared carrier family; nonempty carriers justify
extending local rows to assignments. Scope containment remains explicit.
-/

namespace ImpDichotomy.Complexity.CrucialMaskMachine

open CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {n N : ℕ}

def nativePool (vars : Finset (Fin n)) (domains : CSP.Domains (Fin n) D)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ vars) :
    Fin N → CSP.Heterogeneous.Constraint vars (fun x => (domains x.val : Set D)) :=
  fun i => (typed i).onCarriers vars (hscopes i) domains

theorem poolLe_iff_native (vars : Finset (Fin n)) (domains : CSP.Domains (Fin n) D)
    (hne : ∀ x : vars,(domains x.val).Nonempty)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ vars)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i))
    (i j : Fin N) :
    poolLe (List.ofFn domains) pool i j ↔
      (nativePool vars domains typed hscopes j).WeakerOrEquivalent
        (nativePool vars domains typed hscopes i) :=
  ScopedWeakeningMachine.weaker_represents_iff_native vars domains hne _ _
    (hscopes j) (hscopes i) _ _ (hreps j) (hreps i)

theorem poolLe_eq_native (vars : Finset (Fin n)) (domains : CSP.Domains (Fin n) D)
    (hne : ∀ x : vars,(domains x.val).Nonempty)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ vars)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i)) :
    poolLe (List.ofFn domains) pool = fun i j =>
      (nativePool vars domains typed hscopes j).WeakerOrEquivalent
        (nativePool vars domains typed hscopes i) := by
  funext i j
  exact propext (poolLe_iff_native vars domains hne typed hscopes pool hreps i j)

theorem nativePool_predicate_monotone (vars : Finset (Fin n)) (domains : CSP.Domains (Fin n) D)
    (hne : ∀ x : vars,(domains x.val).Nonempty)
    (typed : Fin N → CSP.ScopedConstraint (Fin n) D)
    (hscopes : ∀ i,(typed i).scope ⊆ vars)
    (pool : Fin N → Clause (D := D)) (hreps : ∀ i,ScopedTableMachine.Represents (typed i) (pool i))
    (i j : Fin N) (h : poolLe (List.ofFn domains) pool i j) :
    (nativePool vars domains typed hscopes i).predicate ⊆
      (nativePool vars domains typed hscopes j).predicate :=
  ((poolLe_iff_native vars domains hne typed hscopes pool hreps i j).mp h).2

end ImpDichotomy.Complexity.CrucialMaskMachine
