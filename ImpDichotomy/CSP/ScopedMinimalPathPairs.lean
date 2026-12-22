import ImpDichotomy.CSP.MinimalPCPathPairs
import ImpDichotomy.CSP.ScopedMinimalPCCycles

/-! # Literal all-four-type full-pair preservation on coded original paths -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D] {w : (Fin r → D) → D}

theorem IsMinimalReductionOfType.coded_full_pair_preservation
    {P : ScopedInstance (Fin n) D} {kind : ReductionKind} {A B : ClosedDomains (X := Fin n) w}
    (hmin : IsMinimalReductionOfType P kind A B)
    (hA : A.domains=P.domains) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,∀ args : Fin r → c.scope → D,
      (∀ j,args j∈c.table) → (fun i => w (fun j => args j i))∈c.table)
    (hcycle : P.IsCycleConsistent) (hsol : (P.withDomains B.domains).Solutions.Nonempty)
    {x y : P.vars} (path : ConstraintPath P.codedInstance x y)
    (hfull : ∀ a∈P.codedDomains x,∀ b∈P.codedDomains y,path.Supports P.codedDomains a b) :
    ∀ a∈B.domains x.val,∀ b∈B.domains y.val,path.Supports (fun z => B.domains z.val) a b := by
  let Ac := A.copy (fun x : P.vars => x.val)
  let Bc := B.copy (fun x : P.vars => x.val)
  have hBA : Ac.subset Bc := fun x => hmin.1.1 x.val
  have hΓ : Preserves P.codedLanguage w := P.codedLanguage_preserves htables
  have hAc : Ac.domains=P.codedDomains := by
    funext x
    exact congrFun hA x.val
  have hfull' : ∀ a∈Ac.domains x,∀ b∈Ac.domains y,path.Supports Ac.domains a b := by
    simpa only [hAc] using hfull
  have hs : ∃ φ∈P.codedInstance.Solutions,Respects Bc.domains φ := by
    obtain ⟨φ,hφ⟩ := hsol
    have h := ((P.withDomains B.domains).codedInstance_solution_iff φ).mpr hφ
    exact ⟨φ,h.1,h.2⟩
  change ∀ a∈Bc.domains x,∀ b∈Bc.domains y,path.Supports Bc.domains a b
  cases kind with
  | absorbing =>
    obtain ⟨term,ht⟩ := hmin.2
    exact path.full_pair_minimal_absorbing Ac Bc hBA hΓ hw.1.1 term
      (fun x => ht x.val x.property) hs hfull'
  | central =>
    exact path.full_pair_minimal_center Ac Bc hBA hΓ hw
      (fun x => hmin.2 x.val x.property) hs hfull'
  | pc =>
    have hc : CSP.IsCycleConsistent P.codedInstance Ac.domains := by simpa only [hAc] using hcycle
    exact path.full_pair_minimal_pc Ac Bc hBA hΓ hw
      (fun x => (hmin.1.2 x.val x.property).1) (fun x => (hmin.1.2 x.val x.property).2.1)
      (fun x => hmin.2 x.val x.property) hc hs hfull'
  | linear =>
    exact path.full_pair_minimal_linear Ac Bc hBA hΓ hw.1.1 hr
      (fun x => (hmin.1.2 x.val x.property).1) (fun x => hmin.2 x.val x.property) hs hfull'

end ImpDichotomy.CSP.ScopedInstance
