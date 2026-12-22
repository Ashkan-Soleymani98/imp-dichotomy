import ImpDichotomy.Complexity.NonlinearDomainCatalogue

/-! # Actual PC kernel classes and the linear-terminal catalogue criterion -/

namespace ImpDichotomy.Complexity.NonlinearDomainCatalogue

open Algebra CSP.AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

def reductionKind (kind : Kind) : CSP.ScopedInstance.ReductionKind :=
  if kind=0 then .absorbing else if kind=1 then .central else .pc

theorem relative_closed {w : (Fin r→D)→D} {S B : Finset D}
    (hS : IsSubuniverse w (S : Set D)) (hBS : B⊆S)
    (hB : IsSubuniverse (restrictedOperation hS) (relative S B)) :
    IsSubuniverse w (B : Set D) := by
  intro values hvalues
  exact hB (fun i => ⟨values i,hBS (hvalues i)⟩) hvalues

theorem candidate_closed (w : (Fin r→D)→D) (kind : Kind) {S B : Finset D}
    (hw : IsIdempotent w) (hB : Candidate w kind S B) : IsSubuniverse w (B : Set D) := by
  obtain ⟨_,hsub,hS,hproperty⟩ := hB
  apply relative_closed hS hsub.subset
  unfold Property at hproperty
  split_ifs at hproperty with h0 h1
  · exact hproperty.closed
  · exact hproperty.closed
  · exact hproperty.closed (restrictedOperation_idempotent hS hw)

theorem choice_pc_minimal (w : (Fin r→D)→D) {S : Finset D}
    (hS : IsSubuniverse w (S : Set D)) (hf : (choice w 2 S).1=true) :
    IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (restrictedOperation hS))
      (relative S (choice w 2 S).2) := by
  classical
  obtain ⟨hB,hmin⟩ := choice_spec w 2 S hf
  obtain ⟨hne,hproper,hclosed,hproperty⟩ := hB
  have hPC : IsPCSubuniverse (restrictedOperation hS) (relative S (choice w 2 S).2) := by
    simpa only [Property,show (2 : Kind)≠0 by decide,show (2 : Kind)≠1 by decide,if_false] using hproperty
  refine ⟨?_,hPC,?_⟩
  · obtain ⟨a,ha⟩ := hne
    exact ⟨⟨a,hproper.subset ha⟩,ha⟩
  · intro C hCne hCsub hCpc
    have hCproper : C≠Set.univ := by
      intro heq
      have hfull : relative S (choice w 2 S).2=Set.univ :=
        Set.eq_univ_of_forall (fun a => hCsub (by rw [heq]; exact Set.mem_univ _))
      exact hproper.ne ((relative_eq_univ_iff S _ hproper.subset).mp hfull)
    have hcandidate : Candidate w 2 S (imageSubset S C) :=
      candidate_imageSubset w 2 hS C hCne hCproper (by
        simpa only [Property,show (2 : Kind)≠0 by decide,show (2 : Kind)≠1 by decide,
          if_false,relative_imageSubset] using hCpc)
    have hsub : imageSubset S C⊆(choice w 2 S).2 := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := (mem_imageSubset S C a).mp ha
      exact hCsub hb
    have heq : imageSubset S C=(choice w 2 S).2 :=
      Finset.eq_of_subset_of_card_le hsub (hmin _ hcandidate)
    rw [←relative_imageSubset S C,heq]

theorem choice_pc_kernel_class (w : (Fin r→D)→D) {S : Finset D}
    (hS : IsSubuniverse w (S : Set D)) (hf : (choice w 2 S).1=true) :
    ∃a : (S : Set D),relative S (choice w 2 S).2=
      {b | (pcKernel (restrictedOperation hS)).setoid.r a b} := by
  have hm := choice_pc_minimal w hS hf
  obtain ⟨a,ha⟩ := hm.1
  exact ⟨a,minimal_pc_is_pcKernel_class hm ha⟩

theorem choice_pc_false_iff (w : (Fin r→D)→D) {S : Finset D}
    (hS : IsSubuniverse w (S : Set D)) :
    (choice w 2 S).1=false ↔
      ∀C : Set (S : Set D),C.Nonempty → IsPCSubuniverse (restrictedOperation hS) C → C=Set.univ := by
  classical
  constructor
  · intro hf C hne hC
    by_contra hp
    have hc : Candidate w 2 S (imageSubset S C) := candidate_imageSubset w 2 hS C hne hp (by
      simpa only [Property,show (2 : Kind)≠0 by decide,show (2 : Kind)≠1 by decide,
        if_false,relative_imageSubset] using hC)
    have ht := (choice_flag_iff w 2 S).mpr ⟨_,hc⟩
    simp only [hf,Bool.false_eq_true] at ht
  · intro hn
    cases hf : (choice w 2 S).1
    · rfl
    · obtain ⟨B,hB,hsub,hclosed,hproperty⟩ := (choice_flag_iff w 2 S).mp hf
      have hC : IsPCSubuniverse (restrictedOperation hS) (relative S B) := by
        simpa only [Property,show (2 : Kind)≠0 by decide,show (2 : Kind)≠1 by decide,if_false] using hproperty
      have hne : (relative S B).Nonempty := by
        obtain ⟨a,ha⟩ := hB
        exact ⟨⟨a,hsub.subset ha⟩,ha⟩
      have he := (relative_eq_univ_iff S B hsub.subset).mp (hn _ hne hC)
      exact (hsub.ne he).elim

theorem linearKernel_ne_top_of_no_choices (w : (Fin r→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) {S : Finset D}
    (hS : IsSubuniverse w (S : Set D)) (hcard : 1<S.card)
    (hBA : (choice w 0 S).1=false) (hcenter : (choice w 1 S).1=false)
    (hPC : (choice w 2 S).1=false) : linearKernel (restrictedOperation hS)≠⊤ := by
  classical
  have hno := (choice_absorbing_false_iff w hS).mp hBA
  have hnc := (choice_center_false_iff w hS).mp hcenter
  have hnp := (choice_pc_false_iff w hS).mp hPC
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  letI : Nontrivial (S : Set D) :=
    ⟨⟨⟨a,ha⟩,⟨b,hb⟩,fun h => hab (congrArg Subtype.val h)⟩⟩
  have hSw := restrictedOperation_isSpecialWeakNearUnanimity hS hw
  obtain ⟨c,hmax,hpc|hlin⟩ := exists_maximal_pc_or_linear_quotient_of_no_center hSw hr hno hnc
  · have hc : IsPCCongruence c := ⟨hpc,
      NoProperBinaryAbsorber.of_surjective c.quotientHom c.quotientHom_surjective hno,
      NoProperCenter.of_surjective c.quotientHom c.quotientHom_surjective hSw hnc⟩
    let a' : (S : Set D) := ⟨a,ha⟩
    have hfull : {b | c.setoid.r a' b}=Set.univ :=
      hnp _ ⟨a',c.setoid.refl a'⟩ (hc.class_isPCSubuniverse a')
    have htop : c=⊤ := (OperationCongruence.eq_top_iff c).mpr (by
      intro u v
      have hu : c.setoid.r a' u := by change u∈{b | c.setoid.r a' b}; rw [hfull]; exact Set.mem_univ _
      have hv : c.setoid.r a' v := by change v∈{b | c.setoid.r a' b}; rw [hfull]; exact Set.mem_univ _
      exact c.setoid.trans (c.setoid.symm hu) hv)
    exact (hmax.1 htop).elim
  · exact linearKernel_ne_top_of_proper_linear_congruence c hmax.1 hlin

end ImpDichotomy.Complexity.NonlinearDomainCatalogue
