import ImpDichotomy.Complexity.MaintainedLinkedPrimeOracle

/-!
# Exact other-prime slices and sound rejection of an empty parameter relation

Only the maintained invariant that actual original solutions lie in the
current affine target is retained for empty-relation rejection. It is a
literal inclusion of the proved original-solution image, not a quotient
lifting or separating-equation assumption.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Algebra CSP CSP.ScopedInstance CSP.Heterogeneous LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

local instance consequencePrimeFact (w : (Fin m → D) → D) (hm : 2 ≤ m) (q : primePalette w hm) :
    Fact q.val.Prime := ⟨primePalette_primes w hm q.property⟩

variable (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsIdempotent w)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀ x,IsSubuniverse w (P.domains x : Set D))
    (hne : P.NonemptyDomains) (hbound : P.BoundedArity R)
    (hmax : 1 < P.maxDomainSize)
    (hproper : ∀ x∈P.vars,1 < (P.domains x).card →
      CSP.AlgebraicReductions.linearKernel (restrictedOperation (hclosed x))≠⊤)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (charts : Data) (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve)
    (flags : Fin (LocalWeakeningMachine.poolInstance w P hbound P.domains).constraints.length → Bool)
    (hflags : (crucialState w hm R charts solve raw).2.2=
      CrucialMaskMachine.pack flags (LocalWeakeningMachine.indexedAvailable (w := w) P hbound raw hraw))

include hmax hproper hIH hflags in
theorem actual_representative_prime_slice (q : primePalette w hm)
    (z : Fin (lookup (charts,q.val)).2.length → ZMod q.val) :
    MaintainedPrimeParameterMachine.test q.val w hm solve (List.ofFn z,((charts,raw),
      CrucialRepresentativeMachine.query (crucialState w hm R charts solve raw)))=true ↔
    Pi.single q z∈fiberParameters
      ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩)
      (fun x => localQuotientHom w hm P hclosed hne x)
      (actualSumParameterMap w hm P hclosed hne raw hraw hw charts) := by
  let Q := LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags
  exact prime_test_iff_parameter_slice w hm raw charts hw P hclosed hne hraw Q.constraints Q.scopes_subset
    (representative_boundedArity w P hbound raw hraw flags)
    (representative_tables_closed w P hbound raw hraw flags) hmax hproper _
    (actual_representative_query_represents w P hbound raw hraw flags hm charts solve hflags) solve hIH q z

include hmax hproper hIH hflags in
theorem wrong_prime_oracle_constant
    (q : primePalette w hm) (c : Fin (lookup (charts,q.val)).2.length → ZMod q.val) (b : ZMod q.val)
    (hmodel : ∀ v,v∈fiberParameters
      ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩)
      (fun x => localQuotientHom w hm P hclosed hne x)
      (actualSumParameterMap w hm P hclosed hne raw hraw hw charts) ↔ AffineLearning.linearValue c (v q)=b)
    (s : primePalette w hm) (hs : s≠q)
    (z : Fin (lookup (charts,s.val)).2.length → ZMod s.val) :
    MaintainedPrimeParameterMachine.test s.val w hm solve (List.ofFn z,((charts,raw),
      CrucialRepresentativeMachine.query (crucialState w hm R charts solve raw)))=true ↔ (0 : ZMod q.val)=b := by
  rw [actual_representative_prime_slice w hm hw P hclosed hne hbound hmax hproper raw hraw charts solve hIH flags hflags s z,hmodel]
  simp only [Pi.single_eq_of_ne hs.symm,AffineLearning.linearValue,Pi.zero_apply,mul_zero,Finset.sum_const_zero]

omit hmax hproper solve hIH hflags in
theorem empty_actual_parameter_relation_unsatisfiable
    (hretains : LinearSolutionImage.realized w hm P hclosed hne raw hraw⊆affineTarget w hm raw charts)
    (hempty : fiberParameters
      ((LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩)
      (fun x => localQuotientHom w hm P hclosed hne x)
      (actualSumParameterMap w hm P hclosed hne raw hraw hw charts)=∅) : ¬P.Solutions.Nonempty := by
  rintro ⟨ψ,hψ⟩
  let Q := (LocalWeakeningMachine.availableRepresentatives (w := w) P hbound raw hraw flags).domainSystem ⟨P.domains,hclosed⟩
  have hQ : (P.domainSystem ⟨P.domains,hclosed⟩).Solutions⊆Q.Solutions :=
    fun a ha => (LocalWeakeningMachine.availableRepresentatives_expanded P hbound hclosed raw hraw flags).solution_pullback ha
  obtain ⟨v,hv⟩ := source_parameter_realization w hm hw P hclosed hne raw hraw charts Q hQ hretains ψ hψ
  have hEmptyQ : fiberParameters Q (fun x => localQuotientHom w hm P hclosed hne x)
      (actualSumParameterMap w hm P hclosed hne raw hraw hw charts)=∅ := hempty
  exact (Set.eq_empty_iff_forall_notMem.mp hEmptyQ) v hv

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
