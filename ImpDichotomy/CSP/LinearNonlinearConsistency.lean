import ImpDichotomy.CSP.LinearNonlinearReductions
import ImpDichotomy.CSP.MinimalLinearTableSupport
import ImpDichotomy.CSP.ScopedMinimalPathPairs

/-! # Actual consistency and path support for algebraic minimal linear classes

Only absence of binary absorbers in the original domains is used.
Centers in those domains are allowed. These statements do not turn the
restriction into an ordinary linear strategy step.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Relations

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem AlgebraicMinimalLinearReduction.oneConsistent_of_feasible
    {P : ScopedInstance X D} {A B : ClosedDomains (X := X) w}
    (h : AlgebraicMinimalLinearReduction P A B) (hr : 2≤r)
    (hone : (P.withDomains A.domains).IsOneConsistent)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hne : ∀ c∈P.constraints,∃ u∈c.table,c.Admissible B.domains u) :
    (P.withDomains B.domains).IsOneConsistent := by
  intro c hc x a ha
  let Ac:=A.copy (fun i : c.scope => i.val)
  let Bc:=B.copy (fun i : c.scope => i.val)
  let R : Set (c.scope → D):=c.admissibleTable A.domains
  have hR : IsSubuniverse (powerOperation w) R := by
    intro rows hrows
    apply (c.mem_admissibleTable A.domains _).mpr
    refine ⟨htables c hc rows (fun j => ((c.mem_admissibleTable A.domains _).mp (hrows j)).1),?_⟩
    intro i
    exact A.closed i.val (fun j => rows j i)
      (fun j => ((c.mem_admissibleTable A.domains _).mp (hrows j)).2 i)
  have hinside : ∀ u∈R,∀ i,u i∈Ac.domains i :=
    fun u hu i => ((c.mem_admissibleTable A.domains u).mp hu).2 i
  have hrestricted : ∃ u∈R,∀ i,u i∈Bc.domains i := by
    obtain ⟨u,hu,hud⟩:=hne c hc
    exact ⟨u,(c.mem_admissibleTable A.domains u).mpr ⟨hu,fun i => h.subset i.val (hud i)⟩,hud⟩
  have honto : ∀ b∈Ac.domains x,∃ u∈R,u x=b := by
    intro b hb
    obtain ⟨u,hu,hud,hux⟩:=hone c hc x b hb
    exact ⟨u,(c.mem_admissibleTable A.domains u).mpr ⟨hu,hud⟩,hux⟩
  have hfull:=Ac.minimal_linear_coordinateImage Bc (fun i => h.subset i.val) hr hR hinside
    (fun i => (h.minimal i.val (P.scopes_subset c hc i.property)).2.1)
    hrestricted x honto (h.no_binary x.val (P.scopes_subset c hc x.property))
    (h.minimal x.val (P.scopes_subset c hc x.property))
  have ha' : a∈restrictedCoordinateImage R (fun i => (Bc.domains i : Set D)) x:=hfull.symm ▸ ha
  obtain ⟨u,hu,hud,hux⟩:=ha'
  exact ⟨u,((c.mem_admissibleTable A.domains u).mp hu).1,hud,hux⟩

variable {n : ℕ}

theorem AlgebraicMinimalLinearReduction.cycleConsistent_of_solutions
    {P : ScopedInstance (Fin n) D} {A B : ClosedDomains (X := Fin n) w}
    (h : AlgebraicMinimalLinearReduction P A B) (hA : A.domains=P.domains)
    (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hsol : (P.withDomains B.domains).Solutions.Nonempty) :
    (P.withDomains B.domains).IsCycleConsistent := by
  let Ac:=A.copy (fun x : P.vars => x.val)
  let Bc:=B.copy (fun x : P.vars => x.val)
  have hΓ : Preserves P.codedLanguage w:=P.codedLanguage_preserves htables
  have hc : CSP.IsCycleConsistent P.codedInstance Ac.domains := by
    change CSP.IsCycleConsistent P.codedInstance (fun x => A.domains x.val)
    rw [hA]
    exact hcycle
  have hs : ∃ φ∈P.codedInstance.Solutions,Respects Bc.domains φ := by
    obtain ⟨φ,hφ⟩:=hsol
    have hp:=((P.withDomains B.domains).codedInstance_solution_iff φ).mpr hφ
    exact ⟨φ,hp.1,hp.2⟩
  change CSP.IsCycleConsistent P.codedInstance Bc.domains
  exact cycleConsistent_minimal_linear Ac Bc (fun x => h.subset x.val) hΓ hr
    (fun x => h.no_binary x.val x.property) (fun x => h.minimal x.val x.property) hc hs

theorem AlgebraicMinimalLinearReduction.coded_full_pair_preservation
    {P : ScopedInstance (Fin n) D} {A B : ClosedDomains (X := Fin n) w}
    (h : AlgebraicMinimalLinearReduction P A B) (hA : A.domains=P.domains)
    (hid : IsIdempotent w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hsol : (P.withDomains B.domains).Solutions.Nonempty)
    {x y : P.vars} (path : ConstraintPath P.codedInstance x y)
    (hfull : ∀ a∈P.codedDomains x,∀ b∈P.codedDomains y,path.Supports P.codedDomains a b) :
    ∀ a∈B.domains x.val,∀ b∈B.domains y.val,path.Supports (fun z => B.domains z.val) a b := by
  let Ac:=A.copy (fun z : P.vars => z.val)
  let Bc:=B.copy (fun z : P.vars => z.val)
  have hΓ : Preserves P.codedLanguage w:=P.codedLanguage_preserves htables
  have hAc : Ac.domains=P.codedDomains := by funext z; exact congrFun hA z.val
  have hfull' : ∀ a∈Ac.domains x,∀ b∈Ac.domains y,path.Supports Ac.domains a b := by
    simpa only [hAc] using hfull
  have hs : ∃ φ∈P.codedInstance.Solutions,Respects Bc.domains φ := by
    obtain ⟨φ,hφ⟩:=hsol
    have hp:=((P.withDomains B.domains).codedInstance_solution_iff φ).mpr hφ
    exact ⟨φ,hp.1,hp.2⟩
  exact path.full_pair_minimal_linear Ac Bc (fun z => h.subset z.val) hΓ hid hr
    (fun z => h.no_binary z.val z.property) (fun z => h.minimal z.val z.property) hs hfull'

end ImpDichotomy.CSP.ScopedInstance
