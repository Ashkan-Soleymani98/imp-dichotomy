import ImpDichotomy.Algebra.RichAffineCoordinates
import ImpDichotomy.Algebra.SpecialWeakNearUnanimity

/-!
# Strongly rich relations preserved by WNU are affine

Zhuk1501.04597 Theorem 6.7 in the arity≥3 case used by the CSP proof.
Every ingredient is proved: reflexive fullness, the actual abelian group,
special-term normalization, additive unique completion, and bijective
coordinate coefficients. The original WNU also preserves the constructed
group's parallelogram relation. No classification interface is assumed.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X : Type} {k r : ℕ}

theorem relation_closed_under_term_operation
    {w : (Fin k → D) → D} {R : Set (X → D)}
    (hR : IsSubuniverse (powerOperation w) R) (term : AlgebraTerm k (Fin r)) :
    IsSubuniverse (powerOperation (term.operation w)) R := by
  intro a ha
  have hmem := hR.term_mem term a ha
  have heq : term.eval (powerOperation w) a = powerOperation (term.operation w) a := by
    funext x
    exact eval_powerOperation w term a x
  exact heq ▸ hmem

theorem stronglyRich_wnu_affine_representation [Fintype D] [Nonempty D]
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 3 ≤ k)
    {n : ℕ} {R : Set (Fin n → D)} (hn : 3 ≤ n) (hrich : StronglyRich R)
    (hR : IsSubuniverse (powerOperation w) R) :
    ∃ group : AddCommGroup D, letI := group;
      IsSubuniverse (powerOperation w) (parallelogramRelation (G := D)) ∧
      ∃ coordinate : Fin n → Equiv.Perm D,
        ∀ a : Fin n → D, a ∈ R ↔ (∑ i : Fin n, coordinate i (a i)) = 0 := by
  obtain ⟨group, hpara⟩ := exists_group_preserving_parallelogram_of_stronglyRich hw (by omega) hn hrich hR
  letI := group
  obtain ⟨m, hm, term, hspecial⟩ := weakNearUnanimity_exists_special_term hk hw
  have hparaterm := relation_closed_under_term_operation hpara term
  have heq : term.operation w = sumOperation := special_wnu_eq_sum_of_parallelogram hspecial hparaterm
  have hRterm := relation_closed_under_term_operation hR term
  have hsumR : IsSubuniverse (powerOperation (sumOperation (G := D) (k := m))) R := heq ▸ hRterm
  have hsumId : IsIdempotent (sumOperation (G := D) (k := m)) := heq ▸ hspecial.1.1
  refine ⟨group, hpara, ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    exact ⟨richAffineCoordinates hrich (by omega) hsumId hsumR,
      richAffineCoordinates_mem_iff hrich (by omega) hsumId hsumR⟩

theorem stronglyRich_wnu_exists_affine_coordinates [Fintype D] [Nonempty D]
    {w : (Fin k → D) → D} (hw : IsWeakNearUnanimity w) (hk : 3 ≤ k)
    {n : ℕ} {R : Set (Fin n → D)} (hn : 3 ≤ n) (hrich : StronglyRich R)
    (hR : IsSubuniverse (powerOperation w) R) :
    ∃ group : AddCommGroup D, letI := group;
      ∃ coordinate : Fin n → Equiv.Perm D,
        ∀ a : Fin n → D, a ∈ R ↔ (∑ i : Fin n, coordinate i (a i)) = 0 := by
  obtain ⟨group, _, coordinate, heq⟩ := stronglyRich_wnu_affine_representation hw hk hn hrich hR
  exact ⟨group, coordinate, heq⟩

end ImpDichotomy.Algebra.OperationClone
