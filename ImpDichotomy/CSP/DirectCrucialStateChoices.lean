import ImpDichotomy.CSP.ConcreteCoverBranchAssembly
import ImpDichotomy.CSP.DirectCoverIrreducibility

/-!
# Actual source-9.6 branch choice on literal current variable types

Original cycle consistency and irreducibility give the actual current
cover consistency, without any intermediate numbering. Original
disconnected cruciality forces every current cover to remain
disconnected. Thus each actual named state has the literal T2, terminal,
or least-numeric-name T3 alternatives used by the concrete evolution.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState

open Algebra AlgebraicReductions ScopedInstance

variable {n r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}
  {A T : ClosedDomains (X := Fin n) w}
  (S : NamedCrucialCoverState (P.domainSystem A) (P.domainOperations A) (fun x => A.relative T x.val))

theorem direct_pathCycle
    (hA : A.domains=P.domains) (hne : P.NonemptyDomains) (hcycle : P.IsCycleConsistent) :
    S.system.IsPathCycleConsistent := by
  have hneA : ∀ x : P.vars,(A.domains x.val).Nonempty := by
    intro x
    simpa only [hA] using hne x.val x.property
  letI (x : P.vars) : Nonempty (A.domains x.val : Set D) := ⟨⟨(hneA x).choose,(hneA x).choose_spec⟩⟩
  have hinitial : P.withDomains A.domains=P := by rw [hA]; rfl
  have hbase := P.domainSystem_pathCycle A (hinitial.symm ▸ hcycle)
  exact S.state.cover.covering.path_cycle (P.domainSystem_scope_injective A) hbase

theorem actual_next_component_alternatives_direct
    (hA : A.domains=P.domains) (hne : P.NonemptyDomains)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (F : ForkData (P.domainSystem A) (P.domainOperations A))
    (hcr : (P.domainSystem A).IsCrucial (P.domainOperations A) (fun x => A.relative T x.val))
    (hnot : ¬F.IsConnected) : S.forks.NextComponentAlternatives S.domains S.names.name := by
  have hneA : ∀ x : P.vars,(A.domains x.val).Nonempty := by
    intro x
    simpa only [hA] using hne x.val x.property
  letI (x : P.vars) : Nonempty (A.domains x.val : Set D) := ⟨⟨(hneA x).choose,(hneA x).choose_spec⟩⟩
  have hinitial : P.withDomains A.domains=P := by rw [hA]; rfl
  have hbase := P.domainSystem_pathCycle A (hinitial.symm ▸ hcycle)
  have hnotS : ¬S.forks.IsConnected := by
    intro hconnected
    have hzero := (S.state.crucial.constraint (Classical.choice S.state.crucial.nonempty)).unsatisfiable
    exact hnot (F.connected_of_unsatisfiable_expanded_cover hcr hbase (P.domainSystem_scope_injective A)
      S.forks S.state.cover.covering hzero hconnected)
  have hnull := nullaryFeasible_of_crucial_forks_not_connected F hcr hnot
  let initial := P.initialStrategy A hA hcycle.oneConsistent hne hnull
  exact S.forks.split_or_terminal_or_oldest_component S.domains S.state.crucial
    (initial.directCoverStrategy_irreducible hcycle hirr S.state.cover) hnotS S.names.name

end ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState
