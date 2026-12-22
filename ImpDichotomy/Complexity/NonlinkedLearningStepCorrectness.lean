import ImpDichotomy.Complexity.NonlinkedBatchPreservation

/-! # Strict rank descent from the actual recomputed omitted probe -/

namespace ImpDichotomy.Complexity.NonlinkedLearningStepMachine

open Algebra Algorithm CSP CSP.ScopedInstance LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open MaintainedSourceEquationInvariant LinearSolutionImage MaintainedNonlinkedQuery MaintainedLinearChartMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

private theorem holds_at_prime (e : IndexedPrimeEquationMachine.Equation) (p : ℕ)
    [Fact p.Prime] (he : e.1 = p) (values : ∀ p : ℕ,ℕ → ZMod p) :
    e.Holds values ↔ PrimeSparseMatrixMachine.SparseHolds p e (values p) := by
  rcases e with ⟨q,b,terms⟩
  dsimp only at he
  subst q
  rfl

theorem omitted_probe_not_new_target
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (rows : MaintainedEquationChartMachine.Rows)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
    (hquery : ScopedInstanceMachine.Represents
      (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags)
      (MaintainedLinearRoundMachine.query w hm R solve (rows,raw)))
    (hcycle : (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).IsCycleConsistent)
    (hnf : ¬(LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).IsFragmented)
    (hnl : ¬(LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).IsLinked)
    (t : LinearAffineProbeMachine.Probe)
    (homit : ¬∃ a ∈ nativeFibre w hm P hclosed hne raw hraw
      (probeVector w hm P hclosed hne raw hraw (MaintainedEquationChartMachine.charts w hm (rows,raw)) t),
      a ∈ ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
        ⟨P.domains,hclosed⟩).Solutions)
    (himage : (NonlinkedImageEquationMachine.run w hm solve
      (MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).1 = true)
    (hgnew : MaintainedEquationChartMachine.allGaussian w hm
      (run w hm solve ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.1 = true) :
    probeVector w hm P hclosed hne raw hraw (MaintainedEquationChartMachine.charts w hm (rows,raw)) t ∉
      affineTarget w hm raw (MaintainedEquationChartMachine.charts w hm
        (run w hm solve ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.1) := by
  intro htarget
  let query := MaintainedLinearRoundMachine.query w hm R solve (rows,raw)
  let batch := NonlinkedImageEquationMachine.rows w hm solve query
  let next := MaintainedEquationBatchMachine.append ((rows,raw),batch)
  let charts := MaintainedEquationChartMachine.charts w hm (rows,raw)
  let point := probeVector w hm P hclosed hne raw hraw charts t
  let vals := MaintainedLinearChartMachine.values w hm (t,(charts,raw))
  have hdense := (MaintainedEquationChartMachine.mem_affineTarget_iff w hm next hgnew point).mp htarget
  have hholds : ∀ e ∈ batch,e.Holds vals := by
    intro e he
    obtain ⟨q,hprime,hterms⟩ := NonlinkedImageEquationMachine.rows_own_prime_terms w hm solve query e he
    letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
    rw [(query_coordinates (R := R) w hm solve (rows,raw) q.val).1] at hterms
    have hr : PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw) e ∈
        MaintainedEquationChartMachine.fieldRows w hm next q := by
      rw [MaintainedEquationChartMachine.fieldRows_append_batch]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by exact decide_eq_true hprime⟩,rfl⟩)
    have hrow := hdense q _ hr
    have hp : point q = fun i => vals q.val ((columns w hm q.val raw).get i) := by
      funext i
      exact coordinates_fromValues w hm P hclosed hne raw hraw vals q i
    rw [hp] at hrow
    exact (holds_at_prime e q.val hprime vals).mpr
      ((PrimeSparseMatrixMachine.vectorEquation_holds_iff q.val _
        (columns_nodup_represents w hm q.val P raw hraw) e hterms (vals q.val)).mp hrow)
  obtain ⟨ψ,hψ,hcodes⟩ := (image_on_reference w hm hw P hclosed hne hbound raw hraw flags query hquery
    hcycle hnf hnl solve hIH vals).mp ⟨himage,hholds⟩
  let a : ∀ x : P.vars,(P.domains x.val : Set D) := fun x => ⟨ψ x,hψ.1 x⟩
  apply homit
  refine ⟨a,(nativeFibre_iff_coordinates w hm P hclosed hne raw hraw point a).mpr ?_,?_⟩
  · have ha : (fun x => codeMap w P hclosed x (a x)) = fromValues w hm P hclosed hne vals :=
      funext (fun x => Subtype.ext (hcodes x))
    rw [ha]
    rfl
  · exact ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem_solutions_iff
      ⟨P.domains,hclosed⟩ a).mpr hψ

theorem actual_rank_decreases
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hbound : P.BoundedArity R)
    (htables : ∀ c ∈ P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩) (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (rows : MaintainedEquationChartMachine.Rows)
    (hbad : MaintainedLinearRoundMachine.full w hm solve (rows,raw) = false)
    (hbranch : MaintainedLearningBranchMachine.isNonlinked w hm R solve (rows,raw) = true)
    (hold : (MaintainedEquationChartMachine.run w hm (rows,raw)).1 = true)
    (himage : (NonlinkedImageEquationMachine.run w hm solve
      (MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).1 = true)
    (hnew : (run w hm solve ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.2.1 = true) :
    MaintainedEquationChartMachine.rank w hm
      (run w hm solve ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.1 <
      MaintainedEquationChartMachine.rank w hm (rows,raw) := by
  let charts := MaintainedEquationChartMachine.charts w hm (rows,raw)
  obtain ⟨flags,_,hflags,_⟩ := actual_crucial_report w hm hw P hclosed hterm.1.2.2.2.1 hbound htables
    hmax hterm.1.2.2.2.2.2.2 raw hraw charts solve hIH hbad
  obtain ⟨t,hrep,_,_,_,hcycle,hnf,hnl,_,_,_,_,_,hpoint,homit⟩ :=
    actual_query_at_flags w hm hw P hclosed hbound htables hterm hmax raw hraw solve hIH rows hbad hbranch flags hflags
  have hgold : MaintainedEquationChartMachine.allGaussian w hm (rows,raw) = true := by
    have hh : LinearEquationTemplateMachine.feasible raw = true ∧
        MaintainedEquationChartMachine.allGaussian w hm (rows,raw) = true := by
      simpa only [MaintainedEquationChartMachine.run,Bool.and_eq_true] using hold
    exact hh.2
  have hgnew : MaintainedEquationChartMachine.allGaussian w hm
      (run w hm solve ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.1 = true :=
    by
      have hh : LinearEquationTemplateMachine.feasible raw = true ∧
          MaintainedEquationChartMachine.allGaussian w hm
            (run w hm solve ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.1 = true := by
        simpa only [run,MaintainedEquationBatchMachine.run,MaintainedEquationChartMachine.run,Bool.and_eq_true] using hnew
      exact hh.2
  exact MaintainedEquationChartMachine.rank_append_batch_lt_of_removed_target w hm (rows,raw) _ hgold hgnew
    (probeVector w hm P hclosed hterm.1.2.2.2.1 raw hraw charts t) hpoint
    (omitted_probe_not_new_target w hm hw P hclosed hterm.1.2.2.2.1 hbound raw hraw solve hIH rows flags hrep
      hcycle hnf hnl t homit himage hgnew)

end ImpDichotomy.Complexity.NonlinkedLearningStepMachine
