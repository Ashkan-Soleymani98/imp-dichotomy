import ImpDichotomy.Complexity.MaintainedNonlinkedQueryGuards
import ImpDichotomy.Complexity.NonlinkedImageEquationCorrectness

/-!
# Fixed-mask nonlinked guards and exact reference-coordinate readback

The fixed mask is proved to be the actual final mask, so its reported
omitted point and its native crucial certificate refer to the same query.
The image equations are read in the original reference class dictionaries.
-/

namespace ImpDichotomy.Complexity.MaintainedNonlinkedQuery

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Heterogeneous LinearEquationDictionary
open MaintainedLinearChartMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem actual_query_at_flags
    (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩)
    (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (rows : MaintainedEquationChartMachine.Rows)
    (hbad : MaintainedLinearRoundMachine.full w hm solve (rows,raw)=false)
    (hbranch : MaintainedLearningBranchMachine.isNonlinked w hm R solve (rows,raw)=true)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length→Bool)
    (hflags : (crucialState w hm R (MaintainedEquationChartMachine.charts w hm (rows,raw)) solve raw).2.2=
      CrucialMaskMachine.pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)) :
    let charts := MaintainedEquationChartMachine.charts w hm (rows,raw)
    let state := crucialState w hm R charts solve raw
    let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
    ∃t : LinearAffineProbeMachine.Probe,
      ScopedInstanceMachine.Represents Q (MaintainedLinearRoundMachine.query w hm R solve (rows,raw)) ∧
      Q.BoundedArity R ∧
      (∀c∈Q.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D))) ∧
      Q.NonemptyDomains ∧ Q.IsCycleConsistent ∧ ¬Q.IsFragmented ∧ ¬Q.IsLinked ∧
      LinearFibreCallMachine.SmallerCorrect Q w R solve ∧
      (∀ψ : P.vars→D,ψ∈P.Solutions → ψ∈Q.Solutions) ∧
      t∈probes w hm charts ∧
      (MaximalCrucialQueryMachine.report solve state).2.1=true ∧
      (MaximalCrucialQueryMachine.report solve state).2.2=assignment w hm (t,(charts,raw)) ∧
      probeVector w hm P hclosed hterm.1.2.2.2.1 raw hraw charts t∈affineTarget w hm raw charts ∧
      ¬∃a∈nativeFibre w hm P hclosed hterm.1.2.2.2.1 raw hraw
        (probeVector w hm P hclosed hterm.1.2.2.2.1 raw hraw charts t),
        a∈(Q.domainSystem ⟨P.domains,hclosed⟩).Solutions := by
  let charts := MaintainedEquationChartMachine.charts w hm (rows,raw)
  obtain ⟨next,t,hnext,hrep,hflag,ht,hname,hcr,hcompat,hcover,hcycle,hirr,hweak,hcoverage⟩ :=
    actual_crucial_terminal_certificate w hm hw P hclosed hterm.1.2.2.2.1 hbound htables
      hterm.1.2.1 hterm.1.2.2.1 hterm.2 hmax hterm.1.2.2.2.2.2.2 raw hraw charts solve hIH hbad
  have hpack : CrucialMaskMachine.pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)=
      CrucialMaskMachine.pack next (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw) :=
    hflags.symm.trans hnext
  have heq : flags=next := funext (fun i=>congrArg Prod.fst (congrFun (List.ofFn_injective hpack) i))
  subst next
  let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
  have hrep' : ScopedInstanceMachine.Represents Q
      (MaintainedLinearRoundMachine.query w hm R solve (rows,raw)) := hrep
  have hself : Q.withDomains P.domains=Q := rfl
  have hcycle' : Q.IsCycleConsistent := by
    have h := Q.cycleConsistent_of_domainSystem_pathCycle ⟨P.domains,hclosed⟩ hcycle
    rwa [hself] at h
  have hnl : ¬Q.IsLinked := by
    intro hlinked
    have hfalse := (MaintainedLearningBranchMachine.selection_false_iff_linked w hm R solve (rows,raw)
      Q (Q.coded_oneConsistent_iff.mp hcycle'.1) hrep').mpr hlinked
    rw [hbranch] at hfalse
    cases hfalse
  refine ⟨t,hrep',representative_boundedArity w P hbound raw hraw flags,
    representative_tables_closed w P hbound raw hraw flags,hterm.1.2.2.2.1,hcycle',
    Q.not_fragmented_of_domainSystem_crucial ⟨P.domains,hclosed⟩ hcr,hnl,hIH,?_,ht,hflag,hname,
    probeVector_mem_affineTarget w hm P hclosed hterm.1.2.2.2.1 raw hraw charts t ht,?_⟩
  · intro ψ hψ
    let a : ∀x : P.vars,(P.domains x.val : Set D) := fun x=>⟨ψ x,hψ.1 x⟩
    exact (Q.domainSystem_solutions_iff ⟨P.domains,hclosed⟩ a).mp
      (hcover.solution_pullback ((P.domainSystem_solutions_iff ⟨P.domains,hclosed⟩ a).mpr hψ))
  · rintro ⟨a,haf,ha⟩
    obtain ⟨selected⟩ := hcr.nonempty
    have hb : a∈(Q.domainSystem ⟨P.domains,hclosed⟩).restrictedSolutions
        (nativeDomains w hm P hclosed hterm.1.2.2.2.1 raw hraw
          (probeVector w hm P hclosed hterm.1.2.2.2.1 raw hraw charts t)) :=
      ⟨ha,(nativeFibre_iff_domains w hm P hclosed hterm.1.2.2.2.1 raw hraw _ a).mp haf⟩
    rw [(hcr.constraint selected).unsatisfiable] at hb
    exact hb

/-- Exact all-prime image equations, expressed using the original reference
class-code inverse. No coordinate renumbering or dictionary identification
is assumed: the representative instance literally retains those fields. -/
theorem image_on_reference
    (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length→Bool)
    (query : ScopedInstanceMachine.Data (D := D))
    (hquery : ScopedInstanceMachine.Represents
      (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags) query)
    (hcycle : (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).IsCycleConsistent)
    (hnf : ¬(LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).IsFragmented)
    (hnl : ¬(LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).IsLinked)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (values : ∀q : ℕ,ℕ→ZMod q) :
    let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
    (NonlinkedImageEquationMachine.run w hm solve query).1=true ∧
      (∀e∈(NonlinkedImageEquationMachine.run w hm solve query).2,e.Holds values) ↔
      ∃ψ∈Q.Solutions,∀x : P.vars,LinearKernelCodeMachine.block w (P.domains x.val) (ψ x)=
        (LinearSolutionImage.fromValues w hm P hclosed hne values x).val := by
  let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
  have h := NonlinkedImageEquationMachine.run_holds_iff_realized w hm Q
    (representative_boundedArity w P hbound raw hraw flags) hclosed
    (representative_tables_closed w P hbound raw hraw flags) hne hw hcycle hnf hnl query hquery solve hIH values
  rw [LinearSolutionImage.mem_realized_iff] at h
  exact h

end ImpDichotomy.Complexity.MaintainedNonlinkedQuery
