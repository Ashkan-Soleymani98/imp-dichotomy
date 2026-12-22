import ImpDichotomy.CSP.NativeScopedCanonicalSystems
import ImpDichotomy.CSP.StrategyCriticalityInductionHypotheses
import ImpDichotomy.CSP.MutualCrucialInductionHypotheses
import ImpDichotomy.CSP.InitialStrategies
import ImpDichotomy.CSP.StrategyExtensions
import ImpDichotomy.CSP.NativeScopedPaths
import ImpDichotomy.CSP.ExpandedDomainRows
import ImpDichotomy.CSP.NativeScopedRestrictions

/-! # The native one-step 9.8 corollary from the actual strategy hypothesis

Physical-coordinate equivalences and exact finite constraint numbering
transport cruciality to the canonical scoped domain system and transport
the resulting parallelogram property back to each original native table.
An actual one-step minimal strategy supplies the smaller final rank.
The false-nullary case is handled directly: if every native table is
empty, the parallelogram conclusion is vacuous. Otherwise cruciality
supplies a row in every table, retaining the nullary feasibility guard.
No independent criticality principle is assumed.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous Relations

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D} {bound : ℕ}

theorem SmallerStrategyCriticalityIH.oneStep (hIH : SmallerStrategyCriticalityIH w bound) :
    SmallerOneStepCriticalityIH w bound := by
  intro n m B T P inst hscope hP kind hmin hproper hrank hTne hone hcycle hirr hcr
  have hBne (x : Fin n) : (B.domains x).Nonempty := by
    obtain ⟨a,ha⟩ := hTne x
    exact ⟨a,hmin.1.1 x ha⟩
  letI : ∀ x : Fin n, Nonempty (B.domains x : Set D) := fun x =>
    ⟨⟨(hBne x).choose,(hBne x).choose_spec⟩⟩
  have hcritical : ∀ j, IsCritical (fun i => B.operation ((P.constraint j).scope i))
      (P.constraint j).relation :=
    fun j => (hcr.constraint j).isCritical (hscope j) (hP j)
  have hpara : ∀ j, HasParallelogramProperty (P.constraint j).relation := by
    by_cases hsome : ∃ j, (P.constraint j).relation.Nonempty
    · obtain ⟨j,hj⟩ := hsome
      obtain ⟨a,hafter,_⟩ := (hcr.constraint j).weakened_solution
      have hrows : ∀ k, (P.constraint k).relation.Nonempty := by
        intro k
        by_cases hkj : k=j
        · exact hkj.symm ▸ hj
        · exact ⟨_,hafter.1 k hkj⟩
      have hnull : P.toScoped.NullaryFeasible := by
        apply P.toScoped_nullaryFeasible_of_rows
        intro k
        obtain ⟨t,ht⟩ := hrows k
        exact ⟨t,ht,(P.constraint k).coherentTuple_of_scope_injective (hscope k) t⟩
      have hcycleRaw := P.toScoped_cycleConsistent hcycle
      have hneRaw : P.toScoped.NonemptyDomains := fun x _ => hBne x
      let S0 := P.toScoped.initialStrategy B rfl hcycleRaw.oneConsistent hneRaw hnull
      have honeRaw : (P.toScoped.withDomains T.domains).IsOneConsistent :=
        P.toScoped_withDomains_oneConsistent T.domains hmin.1.1 hone
      have hneTraw : (P.toScoped.withDomains T.domains).NonemptyDomains := fun x _ => hTne x
      let S := S0.extend kind T hmin.1 hproper honeRaw hneTraw
      have hS : S.IsMinimal := S0.extend_isMinimal
        (P.toScoped.initialStrategy_minimal B rfl hcycleRaw.oneConsistent hneRaw hnull)
        kind T hmin.1 hproper honeRaw hneTraw hmin
      have hzero : S.stages 0=B := by rfl
      have hfinal : S.stages (Fin.last S.length)=T :=
        S0.extend_last_stage kind T hmin.1 hproper honeRaw hneTraw
      have hsmall : DomainProfile.domainRank P.toScoped.vars (S.stages (Fin.last S.length)).domains<bound := by
        rw [hfinal]
        exact hrank
      have hcanon := hcr.toScoped_domainSystem T hscope
      apply P.parallelogram_of_toScoped_domainSystem hscope
      intro k
      have hcanonK : (P.toScoped.domainSystem (S.stages 0)).IsCrucialConstraint
          (P.toScoped.domainOperations (S.stages 0))
          (fun x => (S.stages 0).relative (S.stages (Fin.last S.length)) x.val) k := by
        simpa only [hzero,hfinal] using hcanon.constraint k
      have hparaK := hIH P.toScoped S hS hsmall
        (P.toScoped_constraints_closed B.closed hP) hcycleRaw hirr k hcanonK
      simpa only [hzero] using hparaK
    · intro j
      have hzero : (P.constraint j).relation=∅ :=
        Set.not_nonempty_iff_eq_empty.mp (fun h => hsome ⟨j,h⟩)
      rw [hzero]
      intro free _ a b hab hba hb
      exact False.elim hb
  exact ⟨hcritical,fun j => System.subdirect_of_pathCycle hcycle j,fun j => (hpara j).rectangular⟩

end ImpDichotomy.CSP.ScopedInstance
