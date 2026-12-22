import ImpDichotomy.CSP.LinkedClassStructuralTypes
import ImpDichotomy.CSP.CongruenceLinkedConsistency
import ImpDichotomy.CSP.FiniteRelativeDomains
import ImpDichotomy.CSP.NativeScopedFragmentation
import ImpDichotomy.CSP.NativeScopedRestrictions

/-! # The actual first reduction in Zhuk Theorem 9.4

A nonlinked crucial instance selects an actual maximal congruence above
its actual linked congruence. The first class-union domains are closed,
proper, and have subdirect solutions. The actual simple-quotient
classification makes this one uniform PC or linear reduction. This file
does not assert the subsequent nonlinear strategy of Theorem 9.4.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance Relations

variable {X : Type} {A : X → Type} [∀ x, Finite (A x)] {m r : ℕ} {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x}

theorem System.exists_maximal_linked_congruence
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent) (hnl : ¬P.IsLinked) :
    ∃ x, P.Occurs x ∧ ∃ c : OperationCongruence (w x), c.IsMaximalProper ∧
      ∀ a b, (a,b) ∈ P.LinkedPairs x x → c.setoid.r a b := by
  classical
  unfold System.IsLinked at hnl
  push_neg at hnl
  obtain ⟨x,hx,a,b,hab⟩ := hnl
  let l := P.linkedCongruence hP hr hcycle x
  have hl : l ≠ ⊤ := by
    intro heq
    exact hab ((OperationCongruence.eq_top_iff l).mp heq a b)
  obtain ⟨c,hlc,hmax⟩ := l.exists_maximal_proper_extension hl
  exact ⟨x,hx,c,hmax,fun a b hab => hlc a b hab⟩

theorem System.activeCongruenceLinkedDomain_pc_or_linear
    (hP : P.PreservedBy w) (hr : 2 ≤ r) (hcycle : P.IsPathCycleConsistent)
    (hw : ∀ y, IsSpecialWeakNearUnanimity (w y))
    (hno : ∀ y, NoProperBinaryAbsorber (w y)) (hnc : ∀ y, NoProperCenter (w y))
    (hpaths : ∀ {y z}, P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) (c : OperationCongruence (w x)) (hmax : c.IsMaximalProper)
    (hc : ∀ a b, (a,b) ∈ P.LinkedPairs x x → c.setoid.r a b) (a : A x) :
    ∃ kind, (kind = .pc ∨ kind = .linear) ∧
      UniformStructuralFamily kind w (P.activeCongruenceLinkedDomain c a) := by
  classical
  rcases OperationCongruence.IsMaximalProper.quotient_pc_or_linear hmax (hw x) hr (hno x) (hnc x)
      with hpc | hlin
  · refine ⟨.pc, Or.inl rfl, ?_⟩
    intro y
    by_cases hy : P.Occurs y
    · rw [P.activeCongruenceLinkedDomain_of_occurs c a hy]
      obtain ⟨path⟩ := hpaths hx hy
      exact P.congruenceLinkedDomain_isPC hP (by omega) hcycle path c hc (hw x) (hw y)
        hpc (hno x) (hnc x) a
    · simpa only [System.activeCongruenceLinkedDomain, if_neg hy] using
        (IsPCSubuniverse.univ : IsPCSubuniverse (w y) Set.univ)
  · refine ⟨.linear, Or.inr rfl, ?_⟩
    intro y
    by_cases hy : P.Occurs y
    · rw [P.activeCongruenceLinkedDomain_of_occurs c a hy]
      obtain ⟨path⟩ := hpaths hx hy
      exact P.congruenceLinkedDomain_isLinear hP hr hcycle path c hc (hw y).1.1 hlin a
    · simp only [System.activeCongruenceLinkedDomain, if_neg hy]
      exact ⟨isSubuniverse_univ _, fun _ _ _ _ => trivial⟩

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance Relations

variable {n m r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D}

theorem System.IsCrucial.exists_initial_pc_or_linear_class_reduction
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j, DecidableEq (P.constraint j).Index]
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    (hT : B.subset T) (hTne : ∀ x, (T.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2 ≤ r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsSpecialWeakNearUnanimity w)
    (hno : ∀ x, NoProperBinaryAbsorber (B.operation x))
    (hnc : ∀ x, NoProperCenter (B.operation x))
    (hirr : P.toScoped.IsIrreducible) (hnl : ¬P.IsLinked) :
    ∃ C : ClosedDomains (X := Fin n) w, ∃ kind,
      (kind = .pc ∨ kind = .linear) ∧ HasReductionType P.toScoped kind B C ∧
      IsProperReduction P.toScoped B C ∧
      (P.toScoped.withDomains C.domains).HasSubdirectSolutions ∧
      (∀ y, (C.domains y ∩ T.domains y).Nonempty) := by
  classical
  obtain ⟨x,hx,c,hmax,hc⟩ := P.exists_maximal_linked_congruence hP (by omega) hcycle hnl
  obtain ⟨a,ha⟩ := hTne x
  let a' : (B.domains x : Set D) := ⟨a,hT x ha⟩
  let E := P.activeCongruenceLinkedDomain c a'
  have hE : ∀ y, IsSubuniverse (B.operation y) (E y) :=
    P.activeCongruenceLinkedDomain_closed hP (by omega) hcycle
      (fun y => restrictedOperation_idempotent (B.closed y) hw.1.1) c a'
  let C := B.ofRelativeFamily E hE
  have hpaths : ∀ {y z}, P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z) :=
    fun hy hz => hcr.path_between_occurring hy hz
  obtain ⟨kind,hkind,hfamily⟩ := P.activeCongruenceLinkedDomain_pc_or_linear hP hr hcycle
    (fun y => restrictedOperation_isSpecialWeakNearUnanimity (B.closed y) hw)
    hno hnc hpaths hx c hmax hc a'
  have hrel : (fun y => B.relative C y) = E := funext (B.relative_ofRelativeFamily E hE)
  have htype : HasReductionType P.toScoped kind B C := by
    refine ⟨B.ofRelativeFamily_subset E hE, ?_⟩
    have hfamily' : UniformStructuralFamily kind (fun y => B.operation y) (fun y => B.relative C y) :=
      hrel.symm ▸ hfamily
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
    exact Eq.mp (congrArg (fun S : Set (B.domains x : Set D) => b ∈ S) (B.relative_ofRelativeFamily E hE x)) hb
  have hsub := P.activeCongruenceLinkedDomain_subdirect_solutions
    (hcr.subdirect_solutions_of_irreducible_not_linked P hirr hnl) hpaths hx c a'
  have hEne : ∀ y, (B.relative T y).Nonempty := by
    intro y
    obtain ⟨b,hb⟩ := hTne y
    exact ⟨⟨b,hT y hb⟩,hb⟩
  have hmeet := P.inter_activeCongruenceLinkedDomain_nonempty hEne hone hpaths hx c a' ha
  refine ⟨C,kind,hkind,htype,hproper,P.toScoped_subdirect_of_relativeFamily B E hE hsub,?_⟩
  intro y
  obtain ⟨b,hbT,hbE⟩ := hmeet y
  have hbC : b ∈ B.relative C y :=
    Eq.mp (congrArg (fun S : Set (B.domains y : Set D) => b ∈ S)
      (B.relative_ofRelativeFamily E hE y).symm) hbE
  exact ⟨b.val,Finset.mem_inter.mpr ⟨hbC,hbT⟩⟩

end ImpDichotomy.CSP.Heterogeneous
