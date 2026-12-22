import ImpDichotomy.Complexity.MaintainedParameterProperness
import ImpDichotomy.Complexity.MaintainedCrucialTerminalCertificate
import ImpDichotomy.Complexity.AvailableRepresentativeNativeIrreducibility
import ImpDichotomy.Complexity.NonlinearWeakerState
import ImpDichotomy.CSP.FiniteLinkedParameterEquations

/-!
# Actual linked final representatives give an empty or proper prime hyperplane

The system, quotient maps, full parameter chart and all replacement
coverage are derived from the real maintained-chart/maximal-pool run.
Linkedness is required for that literal final representative system.
The recomputed final omitted probe excludes the full alternative. No
cruciality, separating equation, chart homomorphism or lifting premise
is supplied by the caller.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Relations CSP.Heterogeneous

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem actual_linked_parameter_empty_or_prime_equation
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀ c∈P.constraints,∀ a : Fin m → c.scope → D,
      (∀ i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩)
    (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (hbad : CrucialFibreCoverageMachine.full solve (namedProbes w hm (charts,raw),raw)=false)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
    (hflags : (crucialState w hm R charts solve raw).2.2=
      CrucialMaskMachine.pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw))
    (hlinked : ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem
      ⟨P.domains,hclosed⟩).IsLinked) :
    let hne := hterm.1.2.2.2.1
    let Q := (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩
    fiberParameters Q (fun x => localQuotientHom w hm P hclosed hne x)
      (actualSumParameterMap w hm P hclosed hne raw hraw hw.1.1 charts)=∅ ∨
    ∃ p : ℕ,p.Prime ∧ ∃ f : Parameters w hm charts →+ ZMod p,∃ b : ZMod p,
      f≠0 ∧ Function.Surjective f ∧ f.ker.index=p ∧
      ∀ v,v∈fiberParameters Q (fun x => localQuotientHom w hm P hclosed hne x)
        (actualSumParameterMap w hm P hclosed hne raw hraw hw.1.1 charts) ↔ f v=b := by
  have hNL := hterm.1
  obtain ⟨hone,hcycle,hirr,hne,hfeasible,hnoBC,hproper⟩ := hNL
  obtain ⟨next,t,hnext,hrep,hflag,ht,hname,hcr,hcompat,hcover,hQcycle,hQphysicalIrr,hQsub,hcoverage⟩ :=
    actual_crucial_terminal_certificate w hm hw.1.1 P hclosed hne hbound htables hcycle hirr hterm.2
      hmax hproper raw hraw charts solve hIH hbad
  have hpack : CrucialMaskMachine.pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw)=
      CrucialMaskMachine.pack next (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw) := hflags.symm.trans hnext
  have heq : flags=next := funext (fun i => congrArg Prod.fst (congrFun (List.ofFn_injective hpack) i))
  subst next
  let A : ClosedDomains (X := Fin n) w := ⟨P.domains,hclosed⟩
  let B := A.comap (fun x : P.vars => x.val)
  let Q := (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem A
  have hnull : P.NullaryFeasible := by
    intro c hc _
    obtain ⟨a,ha⟩ := hfeasible c hc
    exact ⟨a,((c.mem_admissibleTable P.domains a).mp ha).1⟩
  have hQirr := LocalWeakeningMachine.availableRepresentatives_native_irreducible P hbound hclosed hne
    hcycle hirr hnull raw hraw flags
  have hclass := fiberParameters_prime_equation_of_finite_linked_kernels
    (A := B) (P := Q) (L := LocalGroup w hm P hclosed hne)
    hcompat ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem_scope_injective A)
    hw hr hQcycle hQirr hlinked
    (fun x => (hnoBC x.val x.property).1) (fun x => (hnoBC x.val x.property).2)
    (fun j => (hcr.constraint j).no_dummy) hQsub
    (localQuotientHom w hm P hclosed hne) (localQuotientHom_surjective w hm P hclosed hne)
    (localQuotientHom_kernel w hm P hclosed hne)
    (actualSumParameterMap w hm P hclosed hne raw hraw hw.1.1 charts)
    (fun selected v => actual_parameter_afterWeakening_coverage w hm hw.1.1 P hclosed hne raw hraw charts
      hbound hmax hproper solve hIH flags hflags selected v)
  have hnotfull := parameter_relation_not_full_of_crucial_probe w hm hw.1.1 P hclosed hne raw hraw charts Q t ht hcr
  rcases hclass with hempty | hfull | hprime
  · exact Or.inl hempty
  · exact False.elim (hnotfull hfull)
  · exact Or.inr hprime

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
