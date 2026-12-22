import ImpDichotomy.Complexity.MaintainedLinkedOracleConsequences
import ImpDichotomy.Complexity.MaintainedPrimeHyperplaneLearning
import ImpDichotomy.Complexity.MaintainedSourceParameterCoordinates
import ImpDichotomy.Complexity.LinearLearningTerminalCompleteness

/-!
# No eligible linked prime cut means the original instance is empty

The source theorem is applied only to the actual final linked query. Its
empty case rejects using the original-image invariant. Its nonempty case
supplies a genuine nonzero prime hyperplane; the actual learner and actual
dual solver then make that prime eligible, contradicting absence.
-/

namespace ImpDichotomy.Complexity.MaintainedLinkedCut

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Heterogeneous LinearKernelWitnessCatalogue LinearEquationDictionary
open MaintainedLinearChartMachine MaintainedSourceEquationInvariant

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

local instance linkedCutPrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

noncomputable def context (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (rows : MaintainedEquationChartMachine.Rows)
    (raw : ScopedInstanceMachine.Data (D := D)) : MaintainedMixedCutMachine.Context (D := D) :=
  ((MaintainedEquationChartMachine.charts w hm (rows,raw),raw),
    CrucialRepresentativeMachine.query
      (crucialState w hm R (MaintainedEquationChartMachine.charts w hm (rows,raw)) solve raw))

theorem round_context_eq (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (rows : MaintainedEquationChartMachine.Rows)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    MaintainedMixedStepMachine.context w hm (MaintainedLinearRoundMachine.stepInput w hm R solve (rows,raw))=
      context w hm R solve rows raw := rfl

theorem noEligibleSound_of_linked (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m→c.scope→D,
      (∀i,a i∈c.table) → (fun x=>w (fun i=>a i x))∈c.table)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩)
    (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (rows : MaintainedEquationChartMachine.Rows)
    (hretains : Retains w hm P hclosed hterm.1.2.2.2.1 raw hraw rows)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length→Bool)
    (hflags : (crucialState w hm R (MaintainedEquationChartMachine.charts w hm (rows,raw)) solve raw).2.2=
      CrucialMaskMachine.pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw))
    (hlinked : ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
      ⟨P.domains,hclosed⟩).IsLinked) : NoEligibleSound w hm P raw R solve rows := by
  intro hold hbad habsent
  let charts := MaintainedEquationChartMachine.charts w hm (rows,raw)
  let ctx := context w hm R solve rows raw
  have hg : MaintainedEquationChartMachine.allGaussian w hm (rows,raw)=true := by
    have hparts : LinearEquationTemplateMachine.feasible raw=true ∧
        MaintainedEquationChartMachine.allGaussian w hm (rows,raw)=true := by
      simpa only [MaintainedEquationChartMachine.run,Bool.and_eq_true] using hold
    exact hparts.2
  have hbad' : CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),raw)=false := hbad
  rcases actual_linked_empty_or_nonzero_prime_oracle w hm hw hr P hclosed hbound htables hterm hmax
      raw hraw charts solve hIH hbad' flags hflags hlinked with hempty|⟨q,c,b,hc,hmodel,horacle⟩
  · exact empty_actual_parameter_relation_unsatisfiable w hm hw.1.1 P hclosed hterm.1.2.2.2.1 hbound
      raw hraw charts flags
      ((retains_iff_realized_subset_affineTarget w hm P hclosed hterm.1.2.2.2.1 raw hraw rows hg).mp hretains) hempty
  · have hgq := (MaintainedEquationChartMachine.allGaussian_eq_true_iff w hm (rows,raw)).mp hg q
    obtain ⟨point,basis,hchart,hpoint,hlin,hspan⟩ := MaintainedEquationChartMachine.current_basis w hm (rows,raw) q hgq
    have hn : MaintainedPrimeCutMachine.hasNonzero q.val w hm (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve ctx=true :=
      MaintainedPrimeCutMachine.nonzero_hyperplane_hasNonzero q.val w hm _ FiniteFieldPinMachine.alphabet_complete
        solve ctx point basis hchart c b hc horacle
    have hd := (MaintainedPrimeCutMachine.sparse_correct_canonical q.val w hm
      (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve ctx point basis hlin hchart).1
    have ha : (MaintainedMixedCutMachine.run w hm solve ctx).1=false := by
      change (MaintainedMixedCutMachine.run w hm solve
        (MaintainedMixedStepMachine.context w hm (MaintainedLinearRoundMachine.stepInput w hm R solve (rows,raw)))).1=false at habsent
      rwa [round_context_eq] at habsent
    rcases MaintainedMixedCutMachine.absent_cases w hm solve ctx ha q with hfalse|hfalse
    · rw [hn] at hfalse
      cases hfalse
    · rw [hd] at hfalse
      cases hfalse

end ImpDichotomy.Complexity.MaintainedLinkedCut
