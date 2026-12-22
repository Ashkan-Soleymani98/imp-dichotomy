import ImpDichotomy.Complexity.MaintainedLinkedCutEligibility

/-!
# The actual selected linked prime cut preserves original solutions

The linked source theorem derives the full mixed parameter relation. Wrong
prime slices are constant and cannot pass the nonzero guard. The selected
prime is therefore its genuine supported prime. Every particular original
realized point is transported through its actual current parameter preimage
and the exact sparse dual row. No new-Gaussian success premise is used.
-/

namespace ImpDichotomy.Complexity.MaintainedLinkedCut

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Heterogeneous LinearKernelWitnessCatalogue LinearEquationDictionary
open MaintainedLinearChartMachine MaintainedSourceEquationInvariant ActiveLinearCoordinateMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

local instance soundLinkedPrimeFact (w : (Fin m→D)→D) (hm : 2 ≤ m) (q : primePalette w hm) : Fact q.val.Prime :=
  ⟨primePalette_primes w hm q.property⟩

theorem selectedCutSound_of_linked (w : (Fin m→D)→D) (hm : 2 ≤ m) (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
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
      ⟨P.domains,hclosed⟩).IsLinked) :
    SelectedCutSound w hm P hclosed hterm.1.2.2.2.1 raw hraw R solve rows := by
  intro hold hbad
  dsimp only
  intro hselected s htag v hv
  let charts := MaintainedEquationChartMachine.charts w hm (rows,raw)
  let ctx := context w hm R solve rows raw
  have hg : MaintainedEquationChartMachine.allGaussian w hm (rows,raw)=true := by
    have hparts : LinearEquationTemplateMachine.feasible raw=true ∧
        MaintainedEquationChartMachine.allGaussian w hm (rows,raw)=true := by
      simpa only [MaintainedEquationChartMachine.run,Bool.and_eq_true] using hold
    exact hparts.2
  have htarget : LinearSolutionImage.realized w hm P hclosed hterm.1.2.2.2.1 raw hraw⊆affineTarget w hm raw charts :=
    (retains_iff_realized_subset_affineTarget w hm P hclosed hterm.1.2.2.2.1 raw hraw rows hg).mp hretains
  have hbad' : CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),raw)=false := hbad
  have hsel : (MaintainedMixedCutMachine.run w hm solve ctx).1=true := by
    change (MaintainedMixedCutMachine.run w hm solve
      (MaintainedMixedStepMachine.context w hm (MaintainedLinearRoundMachine.stepInput w hm R solve (rows,raw)))).1=true at hselected
    rwa [round_context_eq] at hselected
  have htag' : (MaintainedMixedCutMachine.run w hm solve ctx).2.1=s.val := by
    change (MaintainedMixedCutMachine.run w hm solve
      (MaintainedMixedStepMachine.context w hm (MaintainedLinearRoundMachine.stepInput w hm R solve (rows,raw)))).2.1=s.val at htag
    rwa [round_context_eq] at htag
  rcases actual_linked_empty_or_nonzero_prime_oracle w hm hw hr P hclosed hbound htables hterm hmax
      raw hraw charts solve hIH hbad' flags hflags hlinked with hempty|⟨q,c,b,hc,hmodel,horacle⟩
  · have hunsat := empty_actual_parameter_relation_unsatisfiable w hm hw.1.1 P hclosed hterm.1.2.2.2.1 hbound
      raw hraw charts flags htarget hempty
    exact False.elim (hunsat ((realized_nonempty_iff w hm P hclosed hterm.1.2.2.2.1 raw hraw).mp ⟨v,hv⟩))
  · obtain ⟨selected,hnonzero,hdual,hchosen⟩ := MaintainedMixedCutMachine.selected_nonzero_sparse w hm solve ctx hsel
    have hprime : selected=q := by
      by_contra hneq
      have hgs := (MaintainedEquationChartMachine.allGaussian_eq_true_iff w hm (rows,raw)).mp hg selected
      obtain ⟨point,basis,hchart,hpoint,hlin,hspan⟩ := MaintainedEquationChartMachine.current_basis w hm (rows,raw) selected hgs
      have hwrong := wrong_prime_oracle_constant w hm hw.1.1 P hclosed hterm.1.2.2.2.1 hbound hmax
        hterm.1.2.2.2.2.2.2 raw hraw charts solve hIH flags hflags q c b hmodel selected hneq
      by_cases hb : (0 : ZMod q.val)=b
      · have hfull : ∀z : Fin (lookup (charts,selected.val)).2.length→ZMod selected.val,
            MaintainedPrimeParameterMachine.test selected.val w hm solve (List.ofFn z,ctx)=true :=
          fun z=>(hwrong z).mpr hb
        have hz := MaintainedPrimeCutMachine.full_slice_no_nonzero selected.val w hm
          (FiniteFieldPinMachine.alphabet (F := ZMod selected.val)) solve ctx point basis hchart hfull
        rw [hz] at hnonzero
        cases hnonzero
      · have hempty : ∀z : Fin (lookup (charts,selected.val)).2.length→ZMod selected.val,
            MaintainedPrimeParameterMachine.test selected.val w hm solve (List.ofFn z,ctx)=false := by
          intro z
          apply Bool.eq_false_iff.mpr
          intro hz
          exact hb ((hwrong z).mp hz)
        have hz := MaintainedPrimeCutMachine.empty_slice_no_nonzero selected.val w hm
          (FiniteFieldPinMachine.alphabet (F := ZMod selected.val)) solve ctx point basis hchart hempty
        rw [hz] at hnonzero
        cases hnonzero
    subst selected
    have htagq : (MaintainedMixedCutMachine.run w hm solve ctx).2.1=q.val := by
      rw [hchosen]
      rfl
    have hs : s=q := Subtype.ext (htag'.symm.trans htagq)
    subst s
    have hgq := (MaintainedEquationChartMachine.allGaussian_eq_true_iff w hm (rows,raw)).mp hg q
    obtain ⟨point,basis,hchart,hpoint,hlin,hspan⟩ := MaintainedEquationChartMachine.current_basis w hm (rows,raw) q hgq
    let Q := (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩
    have hQ : (P.domainSystem ⟨P.domains,hclosed⟩).Solutions⊆Q.Solutions :=
      fun a ha=>(LocalWeakeningMachine.availableRepresentatives_expanded P hbound hclosed raw hraw flags).solution_pullback ha
    obtain ⟨u,hu,huQ⟩ := realized_parameter_coordinates w hm hw.1.1 P hclosed hterm.1.2.2.2.1 raw hraw charts Q hQ htarget v hv
    have hparameter : v q=AffineEquationTransport.parameterize point basis (u q) := by
      rw [←hu]
      exact parameterChart_apply_canonical w hm raw charts q point basis hchart u
    have hequation : (MaintainedPrimeLearningMachine.sourceEquation q.val w hm
        (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve ctx (lookup (charts,q.val)).2.length).Holds (u q) :=
      (CSP.AffineLearning.learnEquation_correct (FiniteFieldPinMachine.alphabet (F := ZMod q.val))
        FiniteFieldPinMachine.alphabet_complete _ c b horacle (u q)).mpr ((hmodel u).mp huQ)
    have hresult := (MaintainedPrimeCutMachine.sparse_dense_holds_iff_parameter q.val w hm
      (FiniteFieldPinMachine.alphabet (F := ZMod q.val)) solve ctx
      (columns_nodup_represents w hm q.val P raw hraw) point basis hlin hchart (u q)).mpr hequation
    change FiniteFieldColumnElimination.Holds
      (PrimeSparseMatrixMachine.vectorEquation q.val (columns w hm q.val raw)
        (MaintainedMixedCutMachine.run w hm solve ctx).2) (v q)
    rw [hchosen,hparameter]
    exact hresult

end ImpDichotomy.Complexity.MaintainedLinkedCut
