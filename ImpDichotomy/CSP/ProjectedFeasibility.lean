import ImpDichotomy.CSP.TreeDuality

/-!
# Actual feasible rows and domains in projected scoped subinstances

One-consistency, nonempty original domains, and actual feasible nullaries
give an admissible original row in every constraint. Restrict that row to
the displayed projection. Thus even nullary projected tables remain
feasible; no empty-table case is silently omitted.
-/

namespace ImpDichotomy.CSP.ScopedInstance

variable {X D : Type} [DecidableEq X] [DecidableEq D] [Fintype D]

theorem IsProjectedSubinstance.nonemptyDomains {Q P : ScopedInstance X D}
    (h : Q.IsProjectedSubinstance P) (hP : P.NonemptyDomains) : Q.NonemptyDomains := by
  intro x hx
  rw [h.2.1 x hx]
  exact hP x (h.1 hx)

theorem IsProjectedSubinstance.tables_nonempty {Q P : ScopedInstance X D}
    (h : Q.IsProjectedSubinstance P) (hone : P.IsOneConsistent) (hne : P.NonemptyDomains)
    (hnull : P.NullaryFeasible) : ∀ c ∈ Q.constraints, c.table.Nonempty := by
  intro c hc
  obtain ⟨p, hp, S, rfl⟩ := h.2.2 c hc
  obtain ⟨f, hf⟩ := admissibleTable_nonempty_of_oneConsistent hone hne hnull p hp
  obtain ⟨hf, hadm⟩ := (p.mem_admissibleTable P.domains f).mp hf
  let u : (p.project P.domains S).scope → D := fun x => f ⟨x.val, (Finset.mem_inter.mp x.property).1⟩
  refine ⟨u, (p.mem_project_table P.domains S u).mpr ?_⟩
  exact ⟨f, hf, hadm, fun _ => rfl⟩

theorem IsProjectedSubinstance.nullaryFeasible {Q P : ScopedInstance X D}
    (h : Q.IsProjectedSubinstance P) (hone : P.IsOneConsistent) (hne : P.NonemptyDomains)
    (hnull : P.NullaryFeasible) : Q.NullaryFeasible :=
  fun c hc _ => h.tables_nonempty hone hne hnull c hc

end ImpDichotomy.CSP.ScopedInstance
