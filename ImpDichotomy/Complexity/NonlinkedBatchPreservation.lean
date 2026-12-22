import ImpDichotomy.Complexity.NonlinkedEquationColumns
import ImpDichotomy.Complexity.MaintainedNonlinkedReferenceReadback
import ImpDichotomy.Complexity.MaintainedEquationBatchRank
import ImpDichotomy.Complexity.MachineNonlinkedLearningStep

/-! # Actual nonlinked image batches preserve every original CSP solution -/

namespace ImpDichotomy.Complexity.NonlinkedLearningStepMachine

open Algebra Algorithm CSP CSP.ScopedInstance LinearKernelWitnessCatalogue LinearEquationDictionary ActiveLinearCoordinateMachine
open MaintainedSourceEquationInvariant LinearSolutionImage MaintainedNonlinkedQuery

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

local instance batchPreservationPrimeFact (w : (Fin m → D) → D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

private theorem holds_at_prime (e : IndexedPrimeEquationMachine.Equation) (p : ℕ)
    [Fact p.Prime] (he : e.1 = p) (values : ∀ p : ℕ,ℕ → ZMod p) :
    e.Holds values ↔ PrimeSparseMatrixMachine.SparseHolds p e (values p) := by
  rcases e with ⟨q,b,terms⟩
  dsimp only at he
  subst q
  rfl

theorem batch_sound_at_representative
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D)) (hne : P.NonemptyDomains)
    (hbound : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (rows : MaintainedEquationChartMachine.Rows)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
    (hquery : ScopedInstanceMachine.Represents
      (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags)
      (MaintainedLinearRoundMachine.query w hm R solve (rows,raw)))
    (hcycle : (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).IsCycleConsistent)
    (hnf : ¬(LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).IsFragmented)
    (hnl : ¬(LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).IsLinked)
    (hpull : ∀ ψ : P.vars → D,ψ ∈ P.Solutions →
      ψ ∈ (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).Solutions) :
    ∀ v ∈ realized w hm P hclosed hne raw hraw,∀ q : primePalette w hm,
      ∀ e ∈ NonlinkedImageEquationMachine.rows w hm solve (MaintainedLinearRoundMachine.query w hm R solve (rows,raw)),
        e.1 = q.val → FiniteFieldColumnElimination.Holds
          (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw) e) (v q) := by
  rintro _ ⟨a,⟨ψ,hψ,hcodes⟩,rfl⟩ q e he hprime
  letI : Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩
  let values := extendAssignment w hm P hclosed hne (fun x => (a x).val) (fun x => (a x).property)
  have ha := fromValues_eq_of_agrees w hm P hclosed hne a values
    (extendAssignment_agrees w hm P hclosed hne (fun x => (a x).val) (fun x => (a x).property))
  have houtput := (image_on_reference w hm hw P hclosed hne hbound raw hraw flags _ hquery hcycle hnf hnl solve hIH values).mpr
    ⟨ψ,hpull ψ hψ,fun x => (hcodes x).trans (congrArg (fun b => (b x).val) ha).symm⟩
  have hterms : ∀ term ∈ e.2.2,term.1 ∈ columns w hm q.val raw := by
    have h := NonlinkedImageEquationMachine.own_prime_terms w hm solve _ q e he hprime
    rwa [(query_coordinates (R := R) w hm solve (rows,raw) q.val).1] at h
  rw [coordinates_eq_extended w hm P hclosed hne raw hraw a q]
  exact (PrimeSparseMatrixMachine.vectorEquation_holds_iff q.val _
    (columns_nodup_represents w hm q.val P raw hraw) e hterms (values q.val)).mpr
      ((holds_at_prime e q.val hprime values).mp (houtput.2 e he))

theorem actual_batch_retains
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
    (hrows : Retains w hm P hclosed hterm.1.2.2.2.1 raw hraw rows) :
    Retains w hm P hclosed hterm.1.2.2.2.1 raw hraw
      (run w hm solve ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.1.1 := by
  obtain ⟨flags,hrep,_,_,_,_,_,_,_,hcycle,hnf,hnl,_,hpull,_⟩ :=
    actual_nonlinked_query w hm hw P hclosed hbound htables hterm hmax raw hraw solve hIH rows hbad hbranch
  exact append_batch_retains w hm P hclosed hterm.1.2.2.2.1 raw hraw rows _ hrows
    (batch_sound_at_representative w hm hw P hclosed hterm.1.2.2.2.1 hbound raw hraw solve hIH rows
      flags hrep hcycle hnf hnl hpull)

theorem actual_new_infeasible_implies_unsatisfiable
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
    (hrows : Retains w hm P hclosed hterm.1.2.2.2.1 raw hraw rows)
    (hnew : (run w hm solve ((rows,raw),MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).2.2.1 = false) :
    ¬ P.Solutions.Nonempty :=
  infeasible_implies_unsatisfiable w hm P hclosed hterm.1.2.2.2.1 raw hraw _
    (actual_batch_retains w hm hw P hclosed hbound htables hterm hmax raw hraw solve hIH rows hbad hbranch hrows) hnew

theorem actual_image_failure_implies_unsatisfiable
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
    (hfailed : (NonlinkedImageEquationMachine.run w hm solve
      (MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).1 = false) :
    ¬ P.Solutions.Nonempty := by
  obtain ⟨flags,hrep,_,_,_,_,_,_,_,hcycle,hnf,hnl,_,hpull,_⟩ :=
    actual_nonlinked_query w hm hw P hclosed hbound htables hterm hmax raw hraw solve hIH rows hbad hbranch
  rintro ⟨ψ,hψ⟩
  let a : Classes w P := fun x => codeMap w P hclosed x ⟨ψ x,hψ.1 x⟩
  let vals := extendAssignment w hm P hclosed hterm.1.2.2.2.1
    (fun x => (a x).val) (fun x => (a x).property)
  have ha := fromValues_eq_of_agrees w hm P hclosed hterm.1.2.2.2.1 a vals
    (extendAssignment_agrees w hm P hclosed hterm.1.2.2.2.1 (fun x => (a x).val) (fun x => (a x).property))
  have houtput := (image_on_reference w hm hw P hclosed hterm.1.2.2.2.1 hbound raw hraw flags _ hrep
    hcycle hnf hnl solve hIH vals).mpr ⟨ψ,hpull ψ hψ,fun x => by rw [ha];rfl⟩
  have hflag := houtput.1
  rw [show (NonlinkedImageEquationMachine.run w hm solve
    (MaintainedLinearRoundMachine.query w hm R solve (rows,raw))).1 = false from hfailed] at hflag
  cases hflag

end ImpDichotomy.Complexity.NonlinkedLearningStepMachine
