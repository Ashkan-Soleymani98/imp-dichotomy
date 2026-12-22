import ImpDichotomy.Algebra.AffineWeakNearUnanimity
import ImpDichotomy.Algebra.SimpleSumAlgebras

/-!
# Prime-field representation of simple affine special-WNU algebras

This composes the explicit affine calculation with finite simple abelian
group classification. The preserved parallelogram relation is concrete;
no maximal-clone or CSP classification theorem is assumed.
-/

namespace ImpDichotomy.Algebra

variable {G : Type} [AddCommGroup G] [Finite G] [Nontrivial G] {k : ℕ}

theorem simple_special_wnu_exists_prime_equiv
    {w : (Fin k → G) → G} (hw : IsSpecialWeakNearUnanimity w)
    (hR : IsSubuniverse (powerOperation w) (parallelogramRelation (G := G)))
    (hsimple : IsSimple w) :
    ∃ p : ℕ, p.Prime ∧ ∃ e : G ≃ ZMod p,
      ∀ a : Fin k → G, e (w a) = ∑ i : Fin k, e (a i) := by
  have heq : w = sumOperation := special_wnu_eq_sum_of_parallelogram hw hR
  rw [heq] at hsimple
  obtain ⟨p, hp, e, he⟩ := simple_sum_exists_prime_equiv hsimple
  exact ⟨p, hp, e, fun a => heq ▸ he a⟩

end ImpDichotomy.Algebra
