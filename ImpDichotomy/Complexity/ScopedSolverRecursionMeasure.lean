import ImpDichotomy.Complexity.FiniteCSPRecursionBudget
import ImpDichotomy.Complexity.MachineScopedInstanceProjection
import ImpDichotomy.CSP.BoundedScopedArity

/-!
# Actual filtered-table recursion levels of compatible bounded CSP instances

The fixed depth depends only on D and R, not on the number of variables,
constraints or encoded bits. Strict maximum-domain calls may reset the
language rank. Same-domain calls must lower the actual filtered language
rank. No satisfiability or solver premise occurs in these order lemmas.
-/

namespace ImpDichotomy.Complexity.ScopedSolverRecursion

open Algebra FiniteLanguageRanks

variable {D : Type} [Fintype D] [DecidableEq D] {n N m R : ℕ}

abbrev Instance (D : Type) := (n : ℕ) × CSP.ScopedInstance (Fin n) D

def Good (w : (Fin m→D)→D) (R : ℕ) (P : CSP.ScopedInstance (Fin n) D) : Prop :=
  P.BoundedArity R ∧ (∀ x,IsSubuniverse w (P.domains x : Set D)) ∧
    ∀ c∈P.constraints,∀ rows : Fin m→c.scope→D,
      (∀ i,rows i∈c.table) → (fun x => w (fun i => rows i x))∈c.table

def measure (R : ℕ) (P : CSP.ScopedInstance (Fin n) D) : ℕ :=
  FiniteCSPRecursionBudget.budget (bound D R) P.maxDomainSize
    (languageRank R P.domains P.constraints)

def depth (D : Type) [Fintype D] (R : ℕ) : ℕ :=
  Fintype.card D*(bound D R+1)+bound D R+1

def Earlier (R : ℕ) (P : CSP.ScopedInstance (Fin n) D) (Q : CSP.ScopedInstance (Fin N) D) : Prop :=
  Q.maxDomainSize<P.maxDomainSize ∨
    (Q.maxDomainSize≤P.maxDomainSize ∧
      languageRank R Q.domains Q.constraints<languageRank R P.domains P.constraints)

theorem maxDomainSize_le_card (P : CSP.ScopedInstance (Fin n) D) :
    P.maxDomainSize≤Fintype.card D := by
  apply Finset.sup_le
  intro x _
  exact Finset.card_le_univ _

theorem measure_lt_depth (P : CSP.ScopedInstance (Fin n) D) (hR : P.BoundedArity R) :
    measure R P<depth D R := by
  have h := FiniteCSPRecursionBudget.budget_le (bound D R) (Fintype.card D)
    P.maxDomainSize (languageRank R P.domains P.constraints)
    (maxDomainSize_le_card P) (languageRank_le_bound R P.domains P.constraints hR)
  exact Nat.lt_succ_of_le h

theorem measure_lt_of_strict_max (P : CSP.ScopedInstance (Fin n) D)
    (Q : CSP.ScopedInstance (Fin N) D) (hQ : Q.BoundedArity R)
    (hmax : Q.maxDomainSize<P.maxDomainSize) : measure R Q< measure R P :=
  FiniteCSPRecursionBudget.strict_domain_call _ _ _ _ _ hmax
    (languageRank_le_bound R Q.domains Q.constraints hQ)

theorem measure_lt_of_language (P : CSP.ScopedInstance (Fin n) D)
    (Q : CSP.ScopedInstance (Fin N) D) (hmax : Q.maxDomainSize≤P.maxDomainSize)
    (hrank : languageRank R Q.domains Q.constraints<languageRank R P.domains P.constraints) :
    measure R Q< measure R P :=
  FiniteCSPRecursionBudget.weaker_language_call _ _ _ _ _ hmax hrank

theorem measure_lt_of_earlier (P : CSP.ScopedInstance (Fin n) D)
    (Q : CSP.ScopedInstance (Fin N) D) (hQ : Q.BoundedArity R) (h : Earlier R P Q) :
    measure R Q< measure R P := by
  rcases h with h | ⟨hmax,hrank⟩
  · exact measure_lt_of_strict_max P Q hQ h
  · exact measure_lt_of_language P Q hmax hrank

end ImpDichotomy.Complexity.ScopedSolverRecursion
