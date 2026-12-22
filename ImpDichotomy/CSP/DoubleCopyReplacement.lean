import ImpDichotomy.CSP.DoubleCopyPositions
import ImpDichotomy.CSP.LeastCoverWeakening

/-!
# The first crossing is a literal one-constraint replacement

The two adjacent lists differ at exactly the displayed copied position.
Thus every other constraint of the unsatisfiable stage is satisfied by
the actual solution at the next stage.  The least-cover property will
give its simultaneous satisfaction of every strict compatible weakening.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

private theorem ofFn_eq_set_of_eq_except {U : Type*} {n : ℕ} (f g : Fin n → U) (r : Fin n)
    (heq : ∀ j, j ≠ r → g j = f j) :
    List.ofFn g = (List.ofFn f).set r.val (g r) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_set]
  · intro i hi hi'
    by_cases hri : r.val = i
    · subst i
      simp only [List.getElem_ofFn, List.getElem_set_self, Fin.eta]
    · rw [List.getElem_set_ne hri]
      simp only [List.getElem_ofFn]
      apply heq
      intro h
      exact hri (congrArg Fin.val h).symm

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem constraints_next_eq_set (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (r : Fin (F.componentList root).length) :
    constraints F root hk hcycle (prefixTables F root (r.val + 1)) =
      (constraints F root hk hcycle (prefixTables F root r.val)).set (m + r.val)
        (copiedConstraint F root (prefixTables F root (r.val + 1)) r) := by
  have hof := ofFn_eq_set_of_eq_except
    (copiedConstraint F root (prefixTables F root r.val))
    (copiedConstraint F root (prefixTables F root (r.val + 1))) r (by
      intro s hs
      unfold copiedConstraint
      rw [prefixTables_other_unchanged F root r s hs])
  simp only [constraints, List.append_assoc]
  rw [List.set_append_right _ _ (by simp only [List.length_ofFn]; omega)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.set_append_left _ _ (by simpa only [List.length_ofFn] using r.isLt), hof]

theorem before_other_satisfied_of_after (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (a : ∀ z, A (parent F root z))
    (ha : a ∈ (prefixSystem F root hk hcycle (r.val + 1)).Solutions)
    (j : Fin (constraints F root hk hcycle (prefixTables F root r.val)).length)
    (hj : j ≠ copiedPosition F root hk hcycle (prefixTables F root r.val) r) :
    ((prefixSystem F root hk hcycle r.val).constraint j).Satisfies a := by
  have hl : (constraints F root hk hcycle (prefixTables F root r.val)).length =
      (constraints F root hk hcycle (prefixTables F root (r.val + 1))).length := by
    rw [constraints_length, constraints_length]
  let j' : Fin (constraints F root hk hcycle (prefixTables F root (r.val + 1))).length :=
    ⟨j.val, hl ▸ j.isLt⟩
  have hne : m + r.val ≠ j.val := by
    intro heq
    apply hj
    exact Fin.ext heq.symm
  have hget : ((prefixSystem F root hk hcycle (r.val + 1)).constraint j') =
      ((prefixSystem F root hk hcycle r.val).constraint j) := by
    change (constraints F root hk hcycle (prefixTables F root (r.val + 1)))[j.val] =
      (constraints F root hk hcycle (prefixTables F root r.val))[j.val]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    rw [constraints_next_eq_set, List.getElem?_set_ne hne]
  exact hget ▸ ha j'

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
