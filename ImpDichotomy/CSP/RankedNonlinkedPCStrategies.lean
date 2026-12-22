import ImpDichotomy.CSP.CongruenceComponentProfileDescent
import ImpDichotomy.CSP.ClassDomainConsistency
import ImpDichotomy.CSP.RelativePCTargets
import ImpDichotomy.CSP.PCTargetStrategies

/-! # The nonlinked PC strategy with actual strict active-domain descent

This combines the source9.4 class construction and its actual nonlinear
strategy in the crucial-instance application. The first proper reduction
is PC or linear and has a subdirect solution set. All later reductions
are actual minimal nonlinear steps and finish inside the specified PC
reduction. No strategy, tree-feasibility, or class-transport principle is
supplied as an additional premise. The added active-domain rank inequality follows from actual proper class fibers at every occurring variable, including when unused declarations remain unchanged.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance Relations

variable {n m r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D}

theorem System.IsCrucial.exists_ranked_nonlinear_strategy_under_pc_reduction
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j, DecidableEq (P.constraint j).Index]
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    (hTPC : HasReductionType P.toScoped .pc B T)
    (hTne : ∀ x, (T.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2 ≤ r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsSpecialWeakNearUnanimity w)
    (hirr : P.toScoped.IsIrreducible) (hnl : ¬P.IsLinked) :
    ∃ C : ClosedDomains (X := Fin n) w, ∃ kind,
      (kind = .pc ∨ kind = .linear) ∧ HasReductionType P.toScoped kind B C ∧
      IsProperReduction P.toScoped B C ∧
      DomainProfile.domainRank P.toScoped.pruneUnused.vars C.domains <
        DomainProfile.domainRank P.toScoped.vars B.domains ∧
      (P.toScoped.withDomains C.domains).HasSubdirectSolutions ∧
      ∃ S : ReductionStrategy (P.toScoped.withDomains C.domains) w,
        S.IsMinimal ∧ (∀ i, S.kinds i ≠ .linear) ∧
        ∀ y, (S.stages (Fin.last S.length)).domains y ⊆ T.domains y := by
  classical
  have hno : ∀ y, NoProperBinaryAbsorber (B.operation y) :=
    fun y => (hTPC.2 y (Finset.mem_univ _)).1
  have hnc : ∀ y, NoProperCenter (B.operation y) :=
    fun y => (hTPC.2 y (Finset.mem_univ _)).2.1
  obtain ⟨x,hx,c,hmax,hc⟩ := P.exists_maximal_linked_congruence hP (by omega) hcycle hnl
  obtain ⟨a,ha⟩ := hTne x
  let a' : (B.domains x : Set D) := ⟨a,hTPC.1 x ha⟩
  let E := P.activeCongruenceLinkedDomain c a'
  have hE : ∀ y, IsSubuniverse (B.operation y) (E y) :=
    P.activeCongruenceLinkedDomain_closed hP (by omega) hcycle
      (fun y => restrictedOperation_idempotent (B.closed y) hw.1.1) c a'
  let C := B.ofRelativeFamily E hE
  have hpaths : ∀ {y z}, P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z) :=
    fun hy hz => hcr.path_between_occurring hy hz
  have hrank := P.congruenceComponent_active_rank_lt hcycle hpaths hx c hmax.1 hc a' hE
  obtain ⟨kind,hkind,hfamily⟩ := P.activeCongruenceLinkedDomain_pc_or_linear hP hr hcycle
    (fun y => restrictedOperation_isSpecialWeakNearUnanimity (B.closed y) hw)
    hno hnc hpaths hx c hmax hc a'
  have hfirst : HasReductionType P.toScoped kind B C := by
    refine ⟨B.ofRelativeFamily_subset E hE,?_⟩
    have heq : (fun y => B.relative C y) = E := funext (B.relative_ofRelativeFamily E hE)
    have hfamily' : UniformStructuralFamily kind (fun y => B.operation y) (fun y => B.relative C y) :=
      heq.symm ▸ hfamily
    rcases hkind with rfl | rfl
    · exact fun y _ => ⟨hno y,hnc y,hfamily' y⟩
    · exact fun y _ => ⟨hno y,hnc y,hfamily' y⟩
  have hproper : IsProperReduction P.toScoped B C := by
    refine ⟨x,Finset.mem_univ _,?_⟩
    intro heq
    apply P.activeCongruenceLinkedDomain_proper hx c hmax.1 hc a'
    apply Set.eq_univ_of_forall
    intro b
    have hb : b ∈ B.relative C x := by change b.val ∈ C.domains x; exact heq.symm ▸ b.property
    exact Eq.mp (congrArg (fun S : Set (B.domains x : Set D) => b ∈ S)
      (B.relative_ofRelativeFamily E hE x)) hb
  have hsubNative := P.activeCongruenceLinkedDomain_subdirect_solutions
    (hcr.subdirect_solutions_of_irreducible_not_linked P hirr hnl) hpaths hx c a'
  have hsub := P.toScoped_subdirect_of_relativeFamily B E hE hsubNative
  have hTrelativeNe : ∀ y, (B.relative T y).Nonempty := by
    intro y
    obtain ⟨b,hb⟩ := hTne y
    exact ⟨⟨b,hTPC.1 y hb⟩,hb⟩
  have hmeet := P.inter_activeCongruenceLinkedDomain_nonempty hTrelativeNe hone hpaths hx c a' ha
  have hmeetFinite : ∀ y, (C.domains y ∩ T.domains y).Nonempty := by
    intro y
    obtain ⟨b,hbT,hbE⟩ := hmeet y
    have hbC : b ∈ B.relative C y :=
      Eq.mp (congrArg (fun S : Set (B.domains y : Set D) => b ∈ S)
        (B.relative_ofRelativeFamily E hE y).symm) hbE
    exact ⟨b.val,Finset.mem_inter.mpr ⟨hbC,hbT⟩⟩
  let U := T.intersect C
  have hUone : (P.toScoped.withDomains U.domains).IsOneConsistent :=
    P.classDomain_inter_oneConsistent B T hTPC.1 hone hP (by omega) hcycle hw.1.1 c a'
  have hUne : (P.toScoped.withDomains U.domains).NonemptyDomains := by
    intro y _
    simpa only [U,ClosedDomains.intersect,Finset.inter_comm] using hmeetFinite y
  have hUPC : ∀ y ∈ P.toScoped.vars, IsPCSubuniverse (C.operation y) (C.relative U y) := by
    have h := hfirst.pc_target_restriction hw hr
      (fun y _ => (hTPC.2 y (Finset.mem_univ _)).2.2) (fun y _ => hmeetFinite y)
    intro y hy
    exact (C.relative_intersect_self T y).symm ▸ h y hy
  have hCne : (P.toScoped.withDomains C.domains).NonemptyDomains := by
    intro y _
    exact (hmeetFinite y).mono Finset.inter_subset_left
  obtain ⟨b,hb⟩ := hCne x (Finset.mem_univ _)
  obtain ⟨φ,hφ,_⟩ := hsub ⟨x,Finset.mem_univ _⟩ b hb
  have hconstraints : ∀ q ∈ (P.toScoped.withDomains C.domains).constraints,
      IsSubuniverse (powerOperation w) (q.table : Set (q.scope → D)) :=
    P.toScoped_constraints_closed B.closed hP
  obtain ⟨S,hSmin,hSnonlinear,hStop⟩ :=
    ReductionStrategy.exists_minimal_nonlinear_strategy_to_pc_target C rfl hw hr hconstraints
      hsub.cycleConsistent hCne (nullaryFeasible_of_solution hφ) U
      (fun _ => Finset.inter_subset_right) hUPC hUone hUne
  exact ⟨C,kind,hkind,hfirst,hproper,hrank,hsub,S,hSmin,hSnonlinear,
    fun y => (hStop y (Finset.mem_univ _)).trans Finset.inter_subset_left⟩

end ImpDichotomy.CSP.Heterogeneous

