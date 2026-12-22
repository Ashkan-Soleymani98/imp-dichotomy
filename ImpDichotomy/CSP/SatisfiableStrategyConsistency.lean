import ImpDichotomy.CSP.ScopedMinimalIrreducibility
import Mathlib.Order.Fin.Basic

/-! # A satisfiable minimal strategy preserves consistency at every stage

One actual final solution witnesses satisfiability at each prefix because
the literal finite domains shrink. The full four-type Lemma 8.6 can then
be applied successively. No smaller-instance solver hypothesis is used.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {X D : Type} {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

theorem stages_antitone (S : ReductionStrategy P w) :
    Antitone (fun i => (S.stages i).domains) :=
  Fin.antitone_iff_succ_le.mpr (fun i => (S.step i).1)

theorem stage_subset_of_le (S : ReductionStrategy P w)
    {i j : Fin (S.length+1)} (hij : i≤j) :
    ∀ x, (S.stages j).domains x⊆(S.stages i).domains x :=
  S.stages_antitone hij

variable [DecidableEq X] [DecidableEq D]

theorem solution_at_stage_of_final (S : ReductionStrategy P w)
    (hfinal : (P.withDomains (S.stages (Fin.last S.length)).domains).Solutions.Nonempty)
    (i : Fin (S.length+1)) : (P.withDomains (S.stages i).domains).Solutions.Nonempty := by
  obtain ⟨φ,hφ⟩ := hfinal
  exact ⟨φ,(fun x => S.stage_subset_of_le (Fin.le_last i) x.val (hφ.1 x)),hφ.2⟩

theorem consistency_at_stage_of_final_solution {n : ℕ} [Fintype D]
    {P : ScopedInstance (Fin n) D} (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hfinal : (P.withDomains (S.stages (Fin.last S.length)).domains).Solutions.Nonempty)
    (i : Fin (S.length+1)) :
    (P.withDomains (S.stages i).domains).IsCycleConsistent ∧
      (P.withDomains (S.stages i).domains).IsIrreducible := by
  induction i using Fin.induction with
  | zero => simpa only [S.initial] using And.intro hcycle hirr
  | succ i ih =>
    let Q := P.withDomains (S.stages i.castSucc).domains
    have hstep : IsMinimalReductionOfType Q (S.kinds i) (S.stages i.castSucc) (S.stages i.succ) := hS i
    exact hstep.consistency_of_solutions rfl hw hr htables ih.1 ih.2
      (S.solution_at_stage_of_final hfinal i.succ)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
