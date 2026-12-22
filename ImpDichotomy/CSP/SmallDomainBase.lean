import ImpDichotomy.CSP.IrreducibilityBounds

/-! # Exact satisfiability base case for domains of size at most one

The feasibility guard retains all constraints, including false nullaries.
The domain guard retains unused declared variables. Neither a nonempty
ambient carrier nor the existence of an occurring variable is assumed.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {n : ℕ} {D : Type} [DecidableEq D]

theorem solution_unique_of_domains_card_le_one (P : ScopedInstance (Fin n) D)
    (hcard : ∀ x∈P.vars, (P.domains x).card≤1)
    {φ ψ : P.vars → D} (hφ : φ∈P.Solutions) (hψ : ψ∈P.Solutions) : φ=ψ := by
  funext x
  exact (Finset.card_le_one.mp (hcard x.val x.property)) _ (hφ.1 x) _ (hψ.1 x)

theorem solutions_nonempty_iff_of_domains_card_le_one (P : ScopedInstance (Fin n) D)
    (hcard : ∀ x∈P.vars, (P.domains x).card≤1) :
    P.Solutions.Nonempty ↔ P.ConstraintsFeasible ∧ ∀ x∈P.vars, (P.domains x).Nonempty := by
  classical
  constructor
  · rintro ⟨φ,hφ⟩
    exact ⟨P.constraintsFeasible_of_solution hφ,fun x hx => ⟨φ ⟨x,hx⟩,hφ.1 _⟩⟩
  · rintro ⟨hfeasible,hdomains⟩
    let φ : P.vars → D := fun x => (hdomains x.val x.property).choose
    have hφ : ∀ x, φ x∈P.domains x.val := fun x => (hdomains x.val x.property).choose_spec
    refine ⟨φ,hφ,?_⟩
    intro c hc
    obtain ⟨u,hu⟩ := hfeasible c hc
    obtain ⟨hut,hud⟩ := (c.mem_admissibleTable P.domains u).mp hu
    have heq : (fun x : c.scope => φ ⟨x.val,P.scopes_subset c hc x.property⟩)=u := by
      funext x
      exact (Finset.card_le_one.mp (hcard x.val (P.scopes_subset c hc x.property)))
        _ (hφ _) _ (hud x)
    change (fun x : c.scope => φ ⟨x.val,P.scopes_subset c hc x.property⟩)∈c.table
    exact heq.symm ▸ hut

theorem solutions_nonempty_iff_of_maxDomainSize_le_one (P : ScopedInstance (Fin n) D)
    (hsmall : P.maxDomainSize≤1) :
    P.Solutions.Nonempty ↔ P.ConstraintsFeasible ∧ ∀ x∈P.vars, (P.domains x).Nonempty :=
  P.solutions_nonempty_iff_of_domains_card_le_one
    (fun _ hx => (Finset.le_sup (f := fun x => (P.domains x).card) hx).trans hsmall)

theorem solution_unique_of_maxDomainSize_le_one (P : ScopedInstance (Fin n) D)
    (hsmall : P.maxDomainSize≤1)
    {φ ψ : P.vars → D} (hφ : φ∈P.Solutions) (hψ : ψ∈P.Solutions) : φ=ψ :=
  P.solution_unique_of_domains_card_le_one
    (fun _ hx => (Finset.le_sup (f := fun x => (P.domains x).card) hx).trans hsmall) hφ hψ

end ImpDichotomy.CSP.ScopedInstance
