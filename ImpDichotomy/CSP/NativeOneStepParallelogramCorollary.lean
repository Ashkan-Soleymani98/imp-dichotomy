import ImpDichotomy.CSP.NativeOneStepCriticalityCorollary

/-!
# Retaining the full native parallelogram conclusion of smaller-final 9.8

The older one-step adapter returned ForkData, which retains rectangularity
but forgets the stronger all-partition parallelogram property. This
endpoint preserves that full conclusion for later source-9.13 repairs.
Its only induction premise is the same precise smaller-final strategy
criticality hypothesis. Empty native tables retain their vacuous case.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous Relations

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D} {bound n m : ℕ}

theorem SmallerStrategyCriticalityIH.native_oneStep_parallelogram
    (hIH : SmallerStrategyCriticalityIH w bound)
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j,DecidableEq (P.constraint j).Index]
    (hscope : ∀ j,Function.Injective (P.constraint j).scope)
    (hP : P.PreservedBy (fun x => B.operation x))
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind B T)
    (hproper : IsProperReduction P.toScoped B T)
    (hrank : DomainProfile.domainRank P.toScoped.vars T.domains<bound)
    (hTne : ∀ x,(T.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (B.relative T)) (hcycle : P.IsPathCycleConsistent)
    (hirr : P.toScoped.IsIrreducible) (hcr : P.IsCrucial (fun x => B.operation x) (B.relative T)) :
    ∀ j,HasParallelogramProperty (P.constraint j).relation := by
  have hBne (x : Fin n) : (B.domains x).Nonempty := by
    obtain ⟨a,ha⟩ := hTne x
    exact ⟨a,hmin.1.1 x ha⟩
  letI : ∀ x : Fin n,Nonempty (B.domains x : Set D) := fun x =>
    ⟨⟨(hBne x).choose,(hBne x).choose_spec⟩⟩
  by_cases hsome : ∃ j,(P.constraint j).relation.Nonempty
  · obtain ⟨j,hj⟩ := hsome
    obtain ⟨a,hafter,_⟩ := (hcr.constraint j).weakened_solution
    have hrows : ∀ k,(P.constraint k).relation.Nonempty := by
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
    have hzero : S.stages 0=B := rfl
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
    have hpara := hIH P.toScoped S hS hsmall
      (P.toScoped_constraints_closed B.closed hP) hcycleRaw hirr k hcanonK
    simpa only [hzero] using hpara
  · intro j
    have hzero : (P.constraint j).relation=∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun h => hsome ⟨j,h⟩)
    rw [hzero]
    intro free _ a b hab hba hb
    exact False.elim hb

end ImpDichotomy.CSP.ScopedInstance
