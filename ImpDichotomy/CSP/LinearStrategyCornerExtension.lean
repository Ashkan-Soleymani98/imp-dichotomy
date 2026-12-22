import ImpDichotomy.CSP.StructuralDomainChainExtensions
import ImpDichotomy.CSP.StrategyDomainChains
import ImpDichotomy.CSP.BlockwiseLinearMixing
import ImpDichotomy.CSP.MinimalLinearClassReduction
import ImpDichotomy.CSP.MinimalLinearTableSupport
import ImpDichotomy.CSP.StrategyExtensions

/-! # Actual linear terminal extensions and the three-corner argument

The candidate structural chain is constructed before one-consistency or
satisfiability of its final stage is known. Actual old table supports and
the three displayed corners then discharge the nonemptiness step of 9.8
by the checked block-mixing theorem. No solver or extension principle is
used to justify this intermediate construction.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Relations

variable {X D I : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

def appendedLinearChain (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (parent : I → X) (hparent : ∀ i, parent i∈P.vars)
    (B : ClosedDomains (X := X) w)
    (htype : HasReductionType P .linear (S.stages (Fin.last S.length)) B) :
    StructuralDomainChain (fun i => (S.stages 0).operation (parent i)) (S.length+1) := by
  let C := S.domainChain hw hr parent hparent
  let E : ∀ i, Set (S.coordinateCarrier parent i) := fun i => {a | a.val∈B.domains (parent i)}
  have hclosed : ∀ i, IsSubuniverse ((S.stages 0).operation (parent i)) (E i) := by
    intro i args hargs
    exact B.closed (parent i) (fun j => (args j).val) hargs
  have hsub : ∀ i, E i⊆C.domains (Fin.last S.length) i := fun i a ha => htype.1 (parent i) ha
  have hstep : UniformStructuralFamily .linear
      (fun i => restrictedOperation (C.closed (Fin.last S.length) i))
      (fun i => {a : C.domains (Fin.last S.length) i | a.val∈E i}) := by
    intro i
    exact (htype.2 (parent i) (hparent i)).2.2.preimage
      (S.coordinateStageHom parent (Fin.last S.length) i) hr
  exact C.extend .linear E hclosed hsub hstep

@[simp] theorem appendedLinearChain_domains_castSucc (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (parent : I → X) (hparent : ∀ i, parent i∈P.vars)
    (B : ClosedDomains (X := X) w)
    (htype : HasReductionType P .linear (S.stages (Fin.last S.length)) B)
    (j : Fin (S.length+1)) :
    (S.appendedLinearChain hw hr parent hparent B htype).domains j.castSucc=
      S.coordinateDomains parent j := by
  simp [appendedLinearChain,domainChain]

@[simp] theorem appendedLinearChain_domains_last (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (parent : I → X) (hparent : ∀ i, parent i∈P.vars)
    (B : ClosedDomains (X := X) w)
    (htype : HasReductionType P .linear (S.stages (Fin.last S.length)) B) :
    (S.appendedLinearChain hw hr parent hparent B htype).domains (Fin.last (S.length+1))=
      fun i => {a : S.coordinateCarrier parent i | a.val∈B.domains (parent i)} := by
  simp [appendedLinearChain]

@[simp] theorem appendedLinearChain_kinds_last (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (parent : I → X) (hparent : ∀ i, parent i∈P.vars)
    (B : ClosedDomains (X := X) w)
    (htype : HasReductionType P .linear (S.stages (Fin.last S.length)) B) :
    (S.appendedLinearChain hw hr parent hparent B htype).kinds (Fin.last S.length)=.linear := by
  simp [appendedLinearChain]

def coordinateTable (S : ReductionStrategy P w) (c : ScopedConstraint X D) :
    Set (∀ i, S.coordinateCarrier (fun i : c.scope => i.val) i) :=
  {row | (fun i => (row i).val)∈c.table}

theorem coordinateTable_closed (S : ReductionStrategy P w) (c : ScopedConstraint X D)
    (hc : IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D))) :
    IsSubuniverse (Relations.productOperation (fun i : c.scope => (S.stages 0).operation i.val))
      (S.coordinateTable c) := by
  intro rows hrows
  exact hc (fun j i => (rows j i).val) hrows

theorem coordinateTable_stage_subdirect (S : ReductionStrategy P w)
    (c : ScopedConstraint X D) (hc : c∈P.constraints) (j : Fin (S.length+1))
    (i : c.scope) (a : S.coordinateCarrier (fun i : c.scope => i.val) i)
    (ha : a.val∈(S.stages j).domains i.val) :
    ∃ row∈S.coordinateTable c,
      (∀ q, (row q).val∈(S.stages j).domains q.val) ∧ row i=a := by
  obtain ⟨u,hu,hud,hui⟩ := S.oneConsistent j c hc i a.val ha
  have hzero (q : c.scope) : u q∈(S.stages 0).domains q.val := by
    rw [S.initial]
    exact S.stage_subset_original j q.val (hud q)
  exact ⟨fun q => ⟨u q,hzero q⟩,hu,hud,Subtype.ext hui⟩

theorem table_nonempty_of_linear_corners (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (c : ScopedConstraint X D) (hc : c∈P.constraints)
    (hclosed : IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (B : ClosedDomains (X := X) w)
    (htype : HasReductionType P .linear (S.stages (Fin.last S.length)) B)
    (free : Finset c.scope)
    (a b : ∀ i, S.coordinateCarrier (fun i : c.scope => i.val) i)
    (ha : ∀ i, (a i).val∈B.domains i.val)
    (hba : splice (free : Set c.scope) b a∈S.coordinateTable c)
    (hab : splice (free : Set c.scope) a b∈S.coordinateTable c)
    (hbb : b∈S.coordinateTable c) :
    ∃ u∈c.table, c.Admissible B.domains u := by
  let parent : c.scope → X := fun i => i.val
  have hparent : ∀ i, parent i∈P.vars := fun i => P.scopes_subset c hc i.property
  let C := S.appendedLinearChain hw hr parent hparent B htype
  have hsub : ∀ j : Fin (S.length+1), ∀ i, ∀ x∈C.domains j.castSucc i,
      ∃ row∈S.coordinateTable c, (∀ q, row q∈C.domains j.castSucc q) ∧ row i=x := by
    intro j i x hx
    have hx' : x.val∈(S.stages j).domains i.val := by
      simpa only [C,appendedLinearChain_domains_castSucc,coordinateDomains] using hx
    simpa only [C,appendedLinearChain_domains_castSucc,coordinateDomains] using
      S.coordinateTable_stage_subdirect c hc j i x hx'
  have hprefix' : ∃ row∈S.coordinateTable c,
      ∀ i, row i∈C.domains (Fin.last S.length).castSucc i := by
    obtain ⟨u,hu'⟩ := admissibleTable_nonempty_of_oneConsistent
      (S.oneConsistent (Fin.last S.length)) (S.nonempty (Fin.last S.length)) S.nullary c hc
    obtain ⟨hu,hud⟩ := (c.mem_admissibleTable (S.stages (Fin.last S.length)).domains u).mp hu'
    have hzero (i : c.scope) : u i∈(S.stages 0).domains i.val := by
      rw [S.initial]
      exact S.stage_subset_original (Fin.last S.length) i.val (hud i)
    refine ⟨fun i => ⟨u i,hzero i⟩,hu,?_⟩
    simpa only [C,appendedLinearChain_domains_castSucc,coordinateDomains] using hud
  obtain ⟨row,hrow,hrowB⟩ := blockwise_linear_mixing
    (fun i : c.scope => (S.stages 0).operation i.val)
    (fun i => restrictedOperation_isSpecialWeakNearUnanimity ((S.stages 0).closed i.val) hw)
    hr C (by simp [C]) (S.coordinateTable_closed c hclosed) hsub hprefix' free a b
    (by simpa only [C,appendedLinearChain_domains_last] using ha) hba hab hbb
  exact ⟨fun i => (row i).val,hrow,by
    simpa only [C,appendedLinearChain_domains_last] using hrowB⟩

theorem exists_minimal_linear_class_extension (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (α : P.vars → D) (hα : ∀ x : P.vars, α x∈(S.stages (Fin.last S.length)).domains x.val)
    (hno : ∀ x∈P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x))
    (hnc : ∀ x∈P.vars, NoProperCenter ((S.stages (Fin.last S.length)).operation x))
    (hproper : ∃ x∈P.vars, linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤)
    (htables : ∀ c∈P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hfeasible : ∀ c∈P.constraints, ∃ u∈c.table,
      c.Admissible (P.linearClassReduction (S.stages (Fin.last S.length)) α hα hw.1.1).domains u) :
    ∃ T : ReductionStrategy P w, T.IsMinimal ∧ T.length=S.length+1 ∧
      T.stages (Fin.last T.length)=P.linearClassReduction (S.stages (Fin.last S.length)) α hα hw.1.1 ∧
      DomainProfile.domainRank P.vars (T.stages (Fin.last T.length)).domains <
        DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains := by
  let A := S.stages (Fin.last S.length)
  let B := P.linearClassReduction A α hα hw.1.1
  have hmin : IsMinimalReductionOfType P .linear A B :=
    P.linearClassReduction_minimal A α hα hw.1.1 hr hno hnc
  have hp : IsProperReduction P A B := P.linearClassReduction_proper A α hα hw.1.1 hproper
  have hone : (P.withDomains B.domains).IsOneConsistent :=
    hmin.linear_oneConsistent_of_feasible hr (S.oneConsistent (Fin.last S.length)) htables hfeasible
  have hne : (P.withDomains B.domains).NonemptyDomains :=
    P.linearClassReduction_nonempty A α hα hw.1.1
  let T := S.extend .linear B hmin.1 hp hone hne
  have hfinal : T.stages (Fin.last T.length)=B := by
    exact S.extend_last_stage .linear B hmin.1 hp hone hne
  refine ⟨T,S.extend_isMinimal hS .linear B hmin.1 hp hone hne hmin,rfl,hfinal,?_⟩
  rw [hfinal]
  exact hmin.domainRank_lt hp hw hr

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
