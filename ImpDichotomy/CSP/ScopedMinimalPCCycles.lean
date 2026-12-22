import ImpDichotomy.CSP.MinimalPCCycleConsistency
import ImpDichotomy.CSP.ScopedMinimalCycles

/-! # Full four-type scoped minimal-reduction cycle preservation -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D] {w : (Fin r → D) → D}

theorem IsMinimalReductionOfType.cycleConsistent_of_solutions_all_types
    {P : ScopedInstance (Fin n) D} {kind : ReductionKind} {A B : ClosedDomains (X := Fin n) w}
    (hmin : IsMinimalReductionOfType P kind A B)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (htables : ∀ c∈P.constraints,∀ args : Fin r → c.scope → D,
      (∀ j,args j∈c.table) → (fun i => w (fun j => args j i))∈c.table)
    (hcycle : P.IsCycleConsistent) (hsol : (P.withDomains B.domains).Solutions.Nonempty) :
    (P.withDomains B.domains).IsCycleConsistent := by
  by_cases hkind : kind=.pc
  · subst kind
    let Ac := A.copy (fun x : P.vars => x.val)
    let Bc := B.copy (fun x : P.vars => x.val)
    have hBA : Ac.subset Bc := fun x => hmin.1.1 x.val
    have hΓ : Preserves P.codedLanguage w := P.codedLanguage_preserves htables
    have hc : CSP.IsCycleConsistent P.codedInstance Ac.domains := by
      change CSP.IsCycleConsistent P.codedInstance (fun x => A.domains x.val)
      rw [hA]
      exact hcycle
    have hs : ∃ φ∈P.codedInstance.Solutions,Respects Bc.domains φ := by
      obtain ⟨φ,hφ⟩ := hsol
      have h := ((P.withDomains B.domains).codedInstance_solution_iff φ).mpr hφ
      exact ⟨φ,h.1,h.2⟩
    change CSP.IsCycleConsistent P.codedInstance Bc.domains
    exact cycleConsistent_minimal_pc Ac Bc hBA hΓ hw
      (fun x => (hmin.1.2 x.val x.property).1) (fun x => (hmin.1.2 x.val x.property).2.1)
      (fun x => hmin.2 x.val x.property) hc hs
  · exact hmin.cycleConsistent_of_solutions hkind hA hw hr htables hcycle hsol

end ImpDichotomy.CSP.ScopedInstance
