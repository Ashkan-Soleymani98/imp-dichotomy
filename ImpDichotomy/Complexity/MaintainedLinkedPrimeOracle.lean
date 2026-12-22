import ImpDichotomy.Complexity.MaintainedLinkedParameterEquations
import ImpDichotomy.Complexity.MaintainedParameterPrimeSupport
import ImpDichotomy.Complexity.MaintainedParameterProbeSlices
import ImpDichotomy.Complexity.MaintainedRepresentativeQueryGuards

/-!
# The actual linked oracle has one genuine prime and nonzero parameters

The linked parameter theorem supplies its equation; mixed-characteristic
filtering supplies the actual palette prime and its nonzero coefficients.
The final Boolean oracle is the literal first-representative query using
that same maintained chart and the actual smaller-instance program.
Other prime slices are not claimed nonempty or nonconstant.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra Algorithm CSP CSP.ScopedInstance CSP.Heterogeneous LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

local instance oraclePrimeFact (w : (Fin m → D) → D) (hm : 2 ≤ m) (q : primePalette w hm) :
    Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩

theorem actual_linked_empty_or_nonzero_prime_oracle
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
    ∃ (q : primePalette w hm) (c : Fin (lookup (charts,q.val)).2.length → ZMod q.val) (b : ZMod q.val),
      c≠0 ∧
      (∀ v,v∈fiberParameters Q (fun x => localQuotientHom w hm P hclosed hne x)
        (actualSumParameterMap w hm P hclosed hne raw hraw hw.1.1 charts) ↔ AffineLearning.linearValue c (v q)=b) ∧
      ∀ z : Fin (lookup (charts,q.val)).2.length → ZMod q.val,
        MaintainedPrimeParameterMachine.test q.val w hm solve (List.ofFn z,((charts,raw),
          CrucialRepresentativeMachine.query (crucialState w hm R charts solve raw)))=true ↔
            AffineLearning.linearValue c z=b := by
  rcases actual_linked_parameter_empty_or_prime_equation w hm hw hr P hclosed hbound htables hterm
      hmax raw hraw charts solve hIH hbad flags hflags hlinked with hempty | ⟨p,hp,f,b,hf,hsurj,hindex,hchar⟩
  · exact Or.inl hempty
  · letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨q,hq,c,hc,hvalue⟩ := exists_single_prime_coefficients w hm charts f hf
    subst p
    have hmember v : v∈fiberParameters
        ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩)
        (fun x => localQuotientHom w hm P hclosed hterm.1.2.2.2.1 x)
        (actualSumParameterMap w hm P hclosed hterm.1.2.2.2.1 raw hraw hw.1.1 charts) ↔
          AffineLearning.linearValue c (v q)=b := by
      rw [hchar v,hvalue v,PrimeAffine.primeCastHom_rfl]
    refine Or.inr ⟨q,c,b,hc,hmember,?_⟩
    intro z
    let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
    have htest := prime_test_iff_parameter_slice w hm raw charts hw.1.1 P hclosed hterm.1.2.2.2.1 hraw
      Q.constraints Q.scopes_subset (representative_boundedArity w P hbound raw hraw flags)
      (representative_tables_closed w P hbound raw hraw flags) hmax hterm.1.2.2.2.2.2.2
      (CrucialRepresentativeMachine.query (crucialState w hm R charts solve raw))
      (actual_representative_query_represents w P hbound raw hraw flags hm charts solve hflags) solve hIH q z
    exact htest.trans (by simpa only [Pi.single_eq_same] using hmember (Pi.single q z))

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
