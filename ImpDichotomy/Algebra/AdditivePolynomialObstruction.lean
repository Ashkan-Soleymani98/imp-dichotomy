import ImpDichotomy.Algebra.LinearPolynomial

/-!
# No polynomially complete nontrivial additive-group sum algebra

A two-variable selector violates the parallelogram relation. Unlike the
multiplication witness for rings, this proof requires only an additive
commutative group and therefore also applies to actual additive quotients.
-/

namespace ImpDichotomy.Algebra

variable {G : Type} [AddCommGroup G] [Nontrivial G] {k : ℕ}

theorem sumOperation_not_polynomiallyComplete_addGroup :
    ¬ PolynomiallyComplete (sumOperation (G := G) (k := k)) := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  intro hpc
  let select : (Fin 2 → G) → G := fun a => if a 0 = 0 ∧ a 1 = 0 then g else 0
  obtain ⟨term, hterm⟩ := hpc 2 select
  have h := term.eval_sum_parallelogram ![0, 0] ![g, g] ![0, g] ![g, 0]
    (by intro i; fin_cases i <;> simp)
  rw [hterm, hterm, hterm, hterm] at h
  have hzero : g = 0 := by simpa [select, hg] using h
  exact hg hzero

end ImpDichotomy.Algebra
