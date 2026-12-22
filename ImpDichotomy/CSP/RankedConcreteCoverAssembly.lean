import ImpDichotomy.CSP.DirectCrucialStateChoices

/-!
# Source9.6 cover assembly with only the concrete local UNSAT gaps

The proper minimal step supplies the strict smaller-final profile.
The exact smaller9.8 IH supplies every actual current fork certificate.
Original cycle consistency/irreducibility supply all literal current
branch choices; T1 builds the actual initial named state. Consequently
only the concrete source9.11/9.13 local restricted-UNSAT obligations
remain explicit here. No earlier9.6, generic cover-existence, temporal
population, or solution-preservation premise is used.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous Heterogeneous.NamedCrucialCoverState

variable {n r bound : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}
  {A T : ClosedDomains (X := Fin n) w}

theorem exists_terminal_cover_of_ranked_concrete_unsat
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A T)
    (hproper : IsProperReduction P A T) (hA : A.domains=P.domains)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (hbound : DomainProfile.domainRank P.vars A.domains≤bound)
    (hne : (P.withDomains T.domains).NonemptyDomains)
    (hone : (P.withDomains T.domains).IsOneConsistent)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (F : ForkData (P.domainSystem A) (P.domainOperations A))
    (hcr : (P.domainSystem A).IsCrucial (P.domainOperations A) (fun x => A.relative T x.val))
    (hnot : ¬F.IsConnected) (hIH : SmallerOneStepCriticalityIH w bound)
    (hsplit : ∀ S : NamedCrucialCoverState (P.domainSystem A) (P.domainOperations A)
      (fun x => A.relative T x.val),S.SplitUnsatisfiable)
    (hthird : ∀ S : NamedCrucialCoverState (P.domainSystem A) (P.domainOperations A)
      (fun x => A.relative T x.val),∀ hk hc,S.ThirdUnsatisfiable hk hc) :
    ∃ C : NormalizedExpandedCover (P.domainSystem A) (P.domainOperations A),
      Function.Surjective C.parent ∧
      C.system.IsCrucial (fun y => P.domainOperations A (C.parent y))
        (fun y => A.relative T (C.parent y).val) ∧
      Nonempty (NonSubdirectLinkedConnectedSelection C.system
        (fun y => P.domainOperations A (C.parent y))) := by
  classical
  have hneA : ∀ x : P.vars,(A.domains x.val).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := hne x.val x.property
    exact ⟨a,hmin.1.1 x.val ha⟩
  have hneP : P.NonemptyDomains := by
    intro x hx
    simpa only [hA] using hneA ⟨x,hx⟩
  letI (x : P.vars) : Nonempty (A.domains x.val : Set D) :=
    ⟨⟨(hneA x).choose,(hneA x).choose_spec⟩⟩
  have hrelative : ∀ x : P.vars,(A.relative T x.val).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := hne x.val x.property
    exact ⟨⟨a,hmin.1.1 x.val ha⟩,ha⟩
  have hpreserved : (P.domainSystem A).PreservedBy (P.domainOperations A) :=
    fun j => (F.critical j).meet_irreducible.closed
  let forks := fun C : CrucialCoverState (P.domainSystem A) (P.domainOperations A)
      (fun x => A.relative T x.val) =>
    C.forkData_of_ranked_not_connected hmin hproper hA hw hr hbound hne hone hcycle hirr F hcr hnot hIH
  obtain ⟨C⟩ := hcr.exists_initial_coverState hpreserved hrelative
  let initial : NamedCrucialCoverState (P.domainSystem A) (P.domainOperations A)
      (fun x => A.relative T x.val) := ⟨C,forks C,FiniteVariableNames.initial⟩
  obtain ⟨S,hS⟩ := exists_terminal_of_concrete_unsat_branches initial (by omega) hrelative forks
    (fun S => S.direct_pathCycle hA hneP hcycle)
    (fun S => S.actual_next_component_alternatives_direct hA hneP hcycle hirr F hcr hnot)
    hsplit (fun S => hthird S _ _)
  exact ⟨S.state.cover,S.state.parent_surjective,S.state.crucial,hS⟩

end ImpDichotomy.CSP.ScopedInstance
