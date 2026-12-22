import ImpDichotomy.CSP.MinimalDomainProjections
import ImpDichotomy.CSP.CopiedReductions

/-! # Minimal linear restrictions preserve support in every nonempty table

This is the actual scoped-constraint application of source 8.5. Only each
table's restricted nonemptiness is required; no global reduced solution is
assumed. In particular the lemma can certify the next linear strategy
stage before the solver induction supplies a solution.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Relations

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem IsMinimalReductionOfType.linear_oneConsistent_of_feasible
    {P : ScopedInstance X D} {A B : ClosedDomains (X := X) w}
    (hmin : IsMinimalReductionOfType P .linear A B) (hr : 2≤r)
    (hone : (P.withDomains A.domains).IsOneConsistent)
    (htables : ∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hne : ∀ c∈P.constraints, ∃ u∈c.table, c.Admissible B.domains u) :
    (P.withDomains B.domains).IsOneConsistent := by
  intro c hc x a ha
  let Ac := A.copy (fun i : c.scope => i.val)
  let Bc := B.copy (fun i : c.scope => i.val)
  let R : Set (c.scope → D) := c.admissibleTable A.domains
  have hR : IsSubuniverse (powerOperation w) R := by
    intro rows hrows
    apply (c.mem_admissibleTable A.domains _).mpr
    refine ⟨htables c hc rows (fun j => ((c.mem_admissibleTable A.domains _).mp (hrows j)).1), ?_⟩
    intro i
    exact A.closed i.val (fun j => rows j i)
      (fun j => ((c.mem_admissibleTable A.domains _).mp (hrows j)).2 i)
  have hinside : ∀ u∈R, ∀ i, u i∈Ac.domains i := by
    intro u hu i
    exact ((c.mem_admissibleTable A.domains u).mp hu).2 i
  have hrestricted : ∃ u∈R, ∀ i, u i∈Bc.domains i := by
    obtain ⟨u,hu,hud⟩ := hne c hc
    exact ⟨u,(c.mem_admissibleTable A.domains u).mpr
      ⟨hu,fun i => hmin.1.1 i.val (hud i)⟩,hud⟩
  have honto : ∀ b∈Ac.domains x, ∃ u∈R, u x=b := by
    intro b hb
    obtain ⟨u,hu,hud,hux⟩ := hone c hc x b hb
    exact ⟨u,(c.mem_admissibleTable A.domains u).mpr ⟨hu,hud⟩,hux⟩
  have hfull := Ac.minimal_linear_coordinateImage Bc (fun i => hmin.1.1 i.val) hr hR hinside
    (fun i => (hmin.2 i.val (P.scopes_subset c hc i.property)).2.1)
    hrestricted x honto (hmin.1.2 x.val (P.scopes_subset c hc x.property)).1
    (hmin.2 x.val (P.scopes_subset c hc x.property))
  have ha' : a∈restrictedCoordinateImage R (fun i => (Bc.domains i : Set D)) x := hfull.symm ▸ ha
  obtain ⟨u,hu,hud,hux⟩ := ha'
  exact ⟨u,((c.mem_admissibleTable A.domains u).mp hu).1,hud,hux⟩

end ImpDichotomy.CSP.ScopedInstance
