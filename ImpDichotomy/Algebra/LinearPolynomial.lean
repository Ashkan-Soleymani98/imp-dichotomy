import ImpDichotomy.Algebra.LinearAlgebras
import ImpDichotomy.Algebra.PolynomialCompleteness

/-!
# Linear algebras are not polynomially complete

The parallelogram relation is preserved by sums and constants, hence by all
polynomial terms. Multiplication violates it. Projection to a prime-field
coordinate proves the nontrivial linear-algebra case of Zhuk Lemma 7.21.
-/

namespace ImpDichotomy.Algebra

variable {D G X : Type} {k : ℕ}

def sumOperation [AddCommMonoid G] : (Fin k → G) → G := fun a => ∑ i, a i

theorem PolynomialTerm.eval_sum_parallelogram [AddCommMonoid G]
    (term : PolynomialTerm k G X) (a b c d : X → G)
    (habcd : ∀ x, a x + b x = c x + d x) :
    term.eval sumOperation a + term.eval sumOperation b =
      term.eval sumOperation c + term.eval sumOperation d := by
  induction term with
  | var x => exact habcd x
  | constant g => rfl
  | node children ih =>
    change (∑ i, (children i).eval sumOperation a) +
        (∑ i, (children i).eval sumOperation b) =
      (∑ i, (children i).eval sumOperation c) +
        (∑ i, (children i).eval sumOperation d)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => ih i)

theorem sumOperation_not_polynomiallyComplete [Ring G] [Nontrivial G] :
    ¬ PolynomiallyComplete (sumOperation (G := G) (k := k)) := by
  intro hpc
  obtain ⟨term, hterm⟩ := hpc 2 (fun a => a 0 * a 1)
  have h := term.eval_sum_parallelogram ![1, 1] ![0, 0] ![1, 0] ![0, 1]
    (by intro i; fin_cases i <;> simp)
  rw [hterm, hterm, hterm, hterm] at h
  have hbad : (1 : G) = 0 := by simpa using h
  exact one_ne_zero hbad

def LinearWitness.coordinateHom {w : (Fin k → D) → D}
    (h : LinearWitness w) (j : Fin h.dimension) :
    OperationHom w (sumOperation (G := ZMod (h.prime j))) where
  toFun := fun a => h.equiv a j
  map_operation := fun a => congrFun (h.map_operation a) j

theorem LinearWitness.coordinateHom_surjective {w : (Fin k → D) → D}
    (h : LinearWitness w) (j : Fin h.dimension) :
    Function.Surjective (h.coordinateHom j) := by
  intro b
  refine ⟨h.equiv.symm (Function.update (fun q => (0 : ZMod (h.prime q))) j b), ?_⟩
  change h.equiv (h.equiv.symm _) j = b
  simp only [Equiv.apply_symm_apply, Function.update_self]

theorem LinearWitness.not_polynomiallyComplete [Nontrivial D]
    {w : (Fin k → D) → D} (h : LinearWitness w) : ¬ PolynomiallyComplete w := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  have hcoord : ∃ j, h.equiv x j ≠ h.equiv y j := by
    by_contra hno
    push_neg at hno
    exact hxy (h.equiv.injective (funext hno))
  obtain ⟨j, hj⟩ := hcoord
  letI : Fact (h.prime j).Prime := ⟨h.isPrime j⟩
  intro hpc
  exact sumOperation_not_polynomiallyComplete
    (hpc.of_surjective (h.coordinateHom j) (h.coordinateHom_surjective j))

theorem IsLinear.not_polynomiallyComplete [Nontrivial D]
    {w : (Fin k → D) → D} (h : IsLinear w) : ¬ PolynomiallyComplete w := by
  obtain ⟨hid, ⟨witness⟩⟩ := h
  exact witness.not_polynomiallyComplete

end ImpDichotomy.Algebra
