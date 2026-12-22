import ImpDichotomy.CSP.LocalNonlinearDomainPreservation
import ImpDichotomy.Algebra.RelativeSubalgebras

/-! # Closure and actual domain-mass decrease of one local nonlinear step -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {n r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem HasLocalNonlinearChoice.closed_domain
    (A : ClosedDomains (X := Fin n) w) (kind : ReductionKind) (x : Fin n) (B : Finset D)
    (hB : B⊆A.domains x) (choice : HasLocalNonlinearChoice (P := P) A kind x B)
    (hid : IsIdempotent w) : IsSubuniverse w (B : Set D) := by
  let C : Set (A.domains x : Set D) := {a | a.val∈B}
  have hC : IsSubuniverse (A.operation x) C := by
    cases kind with
    | absorbing => exact choice.closed
    | central => exact choice.closed
    | pc => exact choice.2.closed (restrictedOperation_idempotent (A.closed x) hid)
    | linear => exact False.elim choice
  have heq : Subtype.val '' C=(B : Set D) := by
    ext d
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hd
      exact ⟨⟨d,hB hd⟩,hd,rfl⟩
  exact heq ▸ relativeLift_closed (A.closed x) hC

theorem single_domain_closed
    (A : ClosedDomains (X := Fin n) w) (x : Fin n) (B : Finset D)
    (hB : IsSubuniverse w (B : Set D)) :
    ∀ y,IsSubuniverse w ((Function.update A.domains x B) y : Set D) := by
  intro y
  by_cases hy : y=x
  · subst y
    simpa only [Function.update_self] using hB
  · simpa only [Function.update_of_ne hy] using A.closed y

theorem single_domain_mass_lt
    (P : ScopedInstance (Fin n) D) (A : Fin n → Finset D) (x : Fin n) (hx : x∈P.vars)
    (B : Finset D) (hB : B⊆A x) (hproper : B≠A x) :
    (∑ y∈P.vars,((Function.update A x B) y).card)<∑ y∈P.vars,(A y).card := by
  apply Finset.sum_lt_sum
  · intro y hy
    by_cases heq : y=x
    · subst y
      simpa only [Function.update_self] using Finset.card_le_card hB
    · simp only [Function.update_of_ne heq,le_refl]
  · refine ⟨x,hx,?_⟩
    simpa only [Function.update_self] using
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB,hproper⟩)

end ImpDichotomy.CSP.ScopedInstance
