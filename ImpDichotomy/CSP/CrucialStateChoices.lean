import ImpDichotomy.CSP.RankedCrucialCoverForks
import ImpDichotomy.CSP.CrucialComponentChoice

/-!
# Concrete next-component alternatives in every actual crucial cover state

The exact smaller-final criticality IH supplies the actual current fork
data; all its cover, rank, cycle, irreducibility and nullary requirements
are discharged. The proved component choice then returns literal T2
occurrences, a literal terminal linked nonsubdirect selection, or the
actual oldest-nonstable T3 component with ambient subdirectness and a
reduced solution. This is a local choice theorem, not yet existence of a
complete terminating cover evolution.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m r : ℕ} [Fintype X]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin r → A x) → A x} (F : ForkData P w)

def NextComponentAlternatives (domains : ∀ x,Set (A x)) (birth : X → ℕ) : Prop :=
  (∃ x,∃ p q : OccurrenceAt P x,
    F.congruenceAt p∈F.firstCharacteristic x ∧ F.congruenceAt q∈F.firstCharacteristic x ∧
    ¬AreAdjacent (F.congruenceAt p) (F.congruenceAt q) ∧ F.congruenceAt p≠F.congruenceAt q) ∨
  Nonempty (NonSubdirectLinkedConnectedSelection P w) ∨
  (F.MinimalCongruencesAdjacent ∧ ∃ x,∃ p : OccurrenceAt P x,
    ¬F.IsStable x ∧ (∀ y,¬F.IsStable y → birth x≤birth y) ∧
    F.congruenceAt p∈F.firstCharacteristic x ∧ x∈F.componentMinVariables p.val.constraint ∧
    IsSubdirectRelation (F.componentSystem p.val.constraint).Solutions ∧
    ((F.componentSystem p.val.constraint).restrictedSolutions domains).Nonempty)

end ImpDichotomy.CSP.Heterogeneous.ForkData

namespace ImpDichotomy.CSP.Heterogeneous.CrucialCoverState

open Algebra AlgebraicReductions ScopedInstance

variable {n r bound : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}
  {A T : ClosedDomains (X := Fin n) w}
  (S : CrucialCoverState (P.domainSystem A) (P.domainOperations A) (fun x => A.relative T x.val))

theorem actual_next_component_alternatives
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
    (birth : Fin (Fintype.card S.cover.Variables) → ℕ) :
    ∃ G : ForkData S.cover.numberedSystem (fun y => P.domainOperations A (S.cover.numberedParent y)),
      G.NextComponentAlternatives (fun y => A.relative T (S.cover.numberedParent y).val) birth := by
  let C := S.cover
  have hnull := nullaryFeasible_of_crucial_forks_not_connected F hcr hnot
  have hfinal := (hmin.domainRank_lt hproper hw hr).trans_le hbound
  let G := S.numbered_forkData_of_smaller_IH hmin hproper hA hfinal hne hone hcycle hirr hnull hIH
  have hneA : ∀ x : P.vars,(A.domains x.val).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := hne x.val x.property
    exact ⟨a,hmin.1.1 x.val ha⟩
  letI (x : P.vars) : Nonempty (A.domains x.val : Set D) :=
    ⟨⟨(hneA x).choose,(hneA x).choose_spec⟩⟩
  have hinitial : P.withDomains A.domains=P := by rw [hA]; rfl
  have hcycleBase := P.domainSystem_pathCycle A (hinitial.symm ▸ hcycle)
  have hnotG := S.numbered_not_connected F hcr hcycleBase (P.domainSystem_scope_injective A) hnot G
  have hneP : P.NonemptyDomains := by
    intro x hx
    obtain ⟨a,ha⟩ := hneA ⟨x,hx⟩
    exact ⟨a,by rwa [hA] at ha⟩
  let initial := P.initialStrategy A hA hcycle.oneConsistent hneP hnull
  refine ⟨G,?_⟩
  exact G.split_or_terminal_or_oldest_component
    (fun y => A.relative T (C.numberedParent y).val) S.numbered_crucial
    (initial.numberedCoverStrategy_irreducible hcycle hirr C) hnotG birth

end ImpDichotomy.CSP.Heterogeneous.CrucialCoverState
