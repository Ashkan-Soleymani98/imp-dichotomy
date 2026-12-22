import ImpDichotomy.CSP.MinimalProjectedIrreducibility
import ImpDichotomy.CSP.ScopedMinimalPathPairs

/-! # Full Zhuk Lemma 8.6 for all four actual minimal reduction types

Original full paths retain every reduced endpoint pair by the actual
minimal path-pair theorem. Uniform path coding and literal projected
path lifting discharge the linked branch. The constructed fresh-private
formula and its exact repeated-variable image proof discharge the
subdirect branch. Together with the checked cycle theorem this proves
the full source statement, with actual finite scoped instances and no
subdirect-solution or transport principle as an additional premise.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D] {w : (Fin r → D) → D}

theorem IsMinimalReductionOfType.irreducible_of_solutions
    {P : ScopedInstance (Fin n) D} {kind : ReductionKind} {A B : ClosedDomains (X := Fin n) w}
    (hmin : IsMinimalReductionOfType P kind A B)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,∀ args : Fin r → c.scope → D,
      (∀ j,args j∈c.table) → (fun i => w (fun j => args j i))∈c.table)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hsol : (P.withDomains B.domains).Solutions.Nonempty) :
    (P.withDomains B.domains).IsIrreducible := by
  apply hmin.irreducible_of_full_path_preservation hA hw hr htables hcycle hirr hsol
  intro x hx path hfull
  obtain ⟨coded,hcoded⟩ := path.exists_coded_uniform hx hx
  have hfullCoded : ∀ a∈P.codedDomains ⟨x,hx⟩,∀ b∈P.codedDomains ⟨x,hx⟩,
      coded.Supports P.codedDomains a b := by
    intro a ha b hb
    apply (hcoded P.domains a b).mpr
    simpa only [TreePath.withDomains_self] using hfull a ha b hb
  intro a ha b hb
  exact (hcoded B.domains a b).mp
    (hmin.coded_full_pair_preservation hA hw hr htables hcycle hsol coded hfullCoded a ha b hb)

/-- The full cycle-consistency and irreducibility conclusion of source 8.6. -/
theorem IsMinimalReductionOfType.consistency_of_solutions
    {P : ScopedInstance (Fin n) D} {kind : ReductionKind} {A B : ClosedDomains (X := Fin n) w}
    (hmin : IsMinimalReductionOfType P kind A B)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,∀ args : Fin r → c.scope → D,
      (∀ j,args j∈c.table) → (fun i => w (fun j => args j i))∈c.table)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hsol : (P.withDomains B.domains).Solutions.Nonempty) :
    (P.withDomains B.domains).IsCycleConsistent ∧ (P.withDomains B.domains).IsIrreducible :=
  ⟨hmin.cycleConsistent_of_solutions_all_types hA hw hr htables hcycle hsol,
    hmin.irreducible_of_solutions hA hw hr htables hcycle hirr hsol⟩

end ImpDichotomy.CSP.ScopedInstance
