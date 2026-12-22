import ImpDichotomy.Algebra.CyclicTermTransport
import ImpDichotomy.Algebra.SmoothDigraphLoop

/-!
# Prime cyclic terms in finite Taylor algebras

Barto--Kozik Theorem 4.2 for the one-operation Taylor reduct. The strengthened
Smooth Theorem is proved in `SmoothDigraphLoop`; it discharges the final input
of the fully checked Section 4 induction. The resulting syntactic term remains
a polymorphism of every relation preserved by the original Taylor operation.
-/

namespace ImpDichotomy.Algebra

open CyclicCriterion CyclicInduction Reconstruction

variable {D : Type} {k p : ℕ}

theorem minimalLoopPrinciple (k : ℕ) : MinimalLoopPrinciple k := by
  intro hk X instX t ht E hE hsm I hIne hI c hIH hlen
  exact SmoothDigraph.smooth_digraph_minimal_absorbing_loop hk ht hE hsm I hIne hI c hIH hlen

/-- The prime-arity cyclic term theorem, including the actual syntactic
term witness and every translation of its input positions. -/
theorem exists_prime_cyclic_term [Fintype D]
    (hp : p.Prime) (hk : 0 < k) (t : (Fin k → D) → D)
    (ht : IsTaylor t) (hsize : Fintype.card D < p) :
    ∃ term : AlgebraTerm k (ZMod p), ∀ (s : ZMod p) (a : ZMod p → D),
      term.eval t (rotate s a) = term.eval t a := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact cyclicTerm_from_minimalLoopPrinciple (minimalLoopPrinciple k) hp hk t ht hsize

/-- The usual finite-list form of the cyclic term theorem. -/
theorem exists_prime_finCyclic_term [Fintype D] [NeZero p]
    (hp : p.Prime) (hk : 0 < k) (t : (Fin k → D) → D)
    (ht : IsTaylor t) (hsize : Fintype.card D < p) :
    ∃ term : AlgebraTerm k (Fin p), IsFinCyclic (term.operation t) := by
  obtain ⟨term, hcyclic⟩ := exists_prime_cyclic_term hp hk t ht hsize
  exact ⟨finReindexedTerm term, finReindexedTerm_isFinCyclic t term hcyclic⟩

theorem exists_prime_cyclic_termOperation [Fintype D]
    (hp : p.Prime) (hk : 0 < k) (t : (Fin k → D) → D)
    (ht : IsTaylor t) (hsize : Fintype.card D < p) :
    ∃ s : (Fin p → D) → D, IsTermOperation t s ∧ IsIdempotent s ∧ IsFinCyclic s := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨term, hcyclic⟩ := exists_prime_finCyclic_term hp hk t ht hsize
  exact ⟨term.operation t, ⟨term, rfl⟩, term.operation_isIdempotent ht.1, hcyclic⟩

/-- Applying the theorem to a Taylor polymorphism yields prime-arity cyclic
idempotent polymorphisms of the original language. -/
theorem hasTaylor_exists_prime_cyclic_polymorphism [Fintype D]
    (Γ : Language D) (hΓ : HasTaylor Γ) (hp : p.Prime) (hsize : Fintype.card D < p) :
    ∃ s : (Fin p → D) → D, Preserves Γ s ∧ IsIdempotent s ∧ IsFinCyclic s := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k, hk, t, ht, hTaylor⟩ := hΓ
  obtain ⟨term, hcyclic⟩ := exists_prime_cyclic_term hp hk t hTaylor hsize
  exact exists_cyclic_polymorphism_of_translation_cyclic_term Γ t ht hTaylor.1 term hcyclic

end ImpDichotomy.Algebra
