import ImpDichotomy.Algebra.LinearPolynomial
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Simple finite abelian sum algebras

Every additive subgroup defines a congruence for a sum operation. Therefore
algebraic simplicity implies simplicity of the additive group. The checked
classification of finite simple abelian groups then gives a prime-field
sum algebra, completing the group-theoretic step of Zhuk Theorem 5.1(4).
The preceding assertion that a quasilinear special WNU is such a sum is
not assumed or proved here.
-/

namespace ImpDichotomy.Algebra

variable {G : Type} {k : ℕ}

def sumSubgroupCongruence [AddCommGroup G] (H : AddSubgroup G) :
    OperationCongruence (sumOperation (G := G) (k := k)) where
  setoid := {
    r := fun a b => a - b ∈ H
    iseqv := {
      refl := fun a => by simpa only [sub_self] using H.zero_mem
      symm := by
        intro a b hab
        simpa only [neg_sub] using H.neg_mem hab
      trans := by
        intro a b c hab hbc
        have hsum := H.add_mem hab hbc
        have heq : (a - b) + (b - c) = a - c := by abel
        exact heq ▸ hsum
    }
  }
  compatible := by
    intro a b hab
    change (∑ i, a i) - (∑ i, b i) ∈ H
    rw [← Finset.sum_sub_distrib]
    exact H.sum_mem (fun i _ => hab i)

theorem isSimpleAddGroup_of_sum_simple [AddCommGroup G] [Nontrivial G]
    (hsimple : IsSimple (sumOperation (G := G) (k := k))) : IsSimpleAddGroup G where
  toNontrivial := inferInstance
  eq_bot_or_eq_top_of_normal := by
    intro H hnormal
    rcases hsimple (sumSubgroupCongruence (k := k) H) with hdiag | hfull
    · left
      ext a
      constructor
      · intro ha
        have hrel : (sumSubgroupCongruence (k := k) H).setoid.r a 0 := by
          change a - 0 ∈ H
          simpa only [sub_zero] using ha
        exact (hdiag a 0).mp hrel
      · intro ha
        have haeq : a = 0 := ha
        exact haeq.symm ▸ H.zero_mem
    · right
      ext a
      constructor
      · exact fun _ => AddSubgroup.mem_top a
      · intro ha
        have hrel := hfull a 0
        change a - 0 ∈ H at hrel
        simpa only [sub_zero] using hrel

theorem simple_sum_prime_card [Finite G] [AddCommGroup G] [Nontrivial G]
    (hsimple : IsSimple (sumOperation (G := G) (k := k))) : (Nat.card G).Prime := by
  letI : IsSimpleAddGroup G := isSimpleAddGroup_of_sum_simple hsimple
  exact IsSimpleAddGroup.prime_card

/-- A concrete prime-field isomorphism intertwining the basic sum
operation, rather than a classification predicate or an opaque interface. -/
theorem simple_sum_exists_prime_equiv [Finite G] [AddCommGroup G] [Nontrivial G]
    (hsimple : IsSimple (sumOperation (G := G) (k := k))) :
    ∃ p : ℕ, p.Prime ∧ ∃ e : G ≃ ZMod p,
      ∀ a : Fin k → G, e (sumOperation a) = ∑ i : Fin k, e (a i) := by
  letI : IsSimpleAddGroup G := isSimpleAddGroup_of_sum_simple hsimple
  let e : G ≃+ ZMod (Nat.card G) := (zmodAddCyclicAddEquiv (G := G) inferInstance).symm
  refine ⟨Nat.card G, IsSimpleAddGroup.prime_card, e.toEquiv, ?_⟩
  intro a
  exact map_sum e a Finset.univ

end ImpDichotomy.Algebra
