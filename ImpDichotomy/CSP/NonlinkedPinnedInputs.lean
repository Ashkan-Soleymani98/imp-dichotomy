import ImpDichotomy.CSP.NonlinkedComponentAlgebras

/-!
# Partial unary pins inside the original nonlinked components

The original instance supplies paths and the strict component bound.
The pinned instance is not assumed cycle-consistent. Query domains are
actual intersections with the original components, so arbitrary pins
never invalidate the strict maximum bound. Unused pinned domains remain
explicit when solutions are extended after pruning.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations ScopedInstance

variable {D : Type} [Fintype D] [DecidableEq D] {n m : ℕ}
    {B : Fin n→Finset D}

noncomputable def System.pinnedNonlinkedInput
    (P : System (Fin n) (fun x => (B x : Set D)) m) (G : Fin n→Finset D)
    (x : Fin n) (c : (B x : Set D)) : ScopedInstance (Fin n) D :=
  (P.nonlinkedComponentInput x c).withDomains (fun y => P.activeLinkedFiniteDomains x c y∩G y)

theorem System.pinnedNonlinkedInput_maxDomainSize_lt
    (P : System (Fin n) (fun x => (B x : Set D)) m) (G : Fin n→Finset D)
    (hcycle : P.IsPathCycleConsistent)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : Fin n} (hx : P.Occurs x) {a b : (B x : Set D)}
    (hab : (a,b)∉P.LinkedPairs x x) (c : (B x : Set D)) :
    (P.pinnedNonlinkedInput G x c).maxDomainSize<P.toScoped.maxDomainSize := by
  have hle : (P.pinnedNonlinkedInput G x c).maxDomainSize≤(P.nonlinkedComponentInput x c).maxDomainSize := by
    apply Finset.sup_le
    intro y hy
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      (Finset.le_sup (f := fun z => (P.activeLinkedFiniteDomains x c z).card) hy)
  exact hle.trans_lt (P.nonlinkedComponentInput_maxDomainSize_lt hcycle hpaths hx hab c)

set_option maxHeartbeats 1000000 in
theorem System.pinnedNonlinkedInput_satisfiable_iff
    (P : System (Fin n) (fun x => (B x : Set D)) m) (G : Fin n→Finset D)
    (hG : ∀ y,G y⊆B y) (hGne : ∀ y,(G y).Nonempty)
    (x : Fin n) (c : (B x : Set D)) :
    (P.pinnedNonlinkedInput G x c).Solutions.Nonempty ↔
      (P.restrictedSolutions (fun y => P.activeLinkedDomain x c y∩{a | a.val∈G y})).Nonempty := by
  classical
  let C := fun y => P.activeLinkedFiniteDomains x c y∩G y
  have hCB : ∀ y,C y⊆B y := fun y => Finset.inter_subset_left.trans (P.activeLinkedFiniteDomains_subset x c y)
  have heq : (P.restrictedSolutions (fun y => {a : (B y : Set D) | a.val∈C y})).Nonempty ↔
      (P.restrictedSolutions (fun y => P.activeLinkedDomain x c y∩{a | a.val∈G y})).Nonempty := by
    constructor
    · rintro ⟨a,ha,hC⟩
      exact ⟨a,ha,fun y => ⟨(P.mem_activeLinkedFiniteDomains_iff x c y (a y)).mp (Finset.mem_inter.mp (hC y)).1,
        (Finset.mem_inter.mp (hC y)).2⟩⟩
    · rintro ⟨a,ha,hC⟩
      exact ⟨a,ha,fun y => Finset.mem_inter.mpr
        ⟨(P.mem_activeLinkedFiniteDomains_iff x c y (a y)).mpr (hC y).1,(hC y).2⟩⟩
  rw [←heq,←P.toScoped_withDomains_solutions_nonempty_iff C hCB]
  change (P.toScoped.withDomains C).pruneUnused.Solutions.Nonempty ↔ (P.toScoped.withDomains C).Solutions.Nonempty
  constructor
  · rintro ⟨a,ha⟩
    have hCne : (P.toScoped.withDomains C).NonemptyDomains := by
      intro y _
      by_cases hy : P.Occurs y
      · let y' : (P.toScoped.withDomains C).pruneUnused.vars :=
          ⟨y,(P.toScoped.mem_activeVariables y).mpr ((P.toScoped_occurs_iff y).mpr hy)⟩
        exact ⟨a y',ha.1 y'⟩
      · obtain ⟨b,hb⟩ := hGne y
        refine ⟨b,Finset.mem_inter.mpr ⟨?_,hb⟩⟩
        apply (P.mem_activeLinkedFiniteDomains_iff x c y ⟨b,hG y hb⟩).mpr
        simp only [System.activeLinkedDomain,if_neg hy,Set.mem_univ]
    obtain ⟨b,hb,_⟩ := (P.toScoped.withDomains C).solution_extension_of_pruneUnused hCne ha
    exact ⟨b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨_,(P.toScoped.withDomains C).activeAssignment_solution ha⟩

theorem System.pinned_satisfiable_iff_exists_nonlinked_input
    (P : System (Fin n) (fun x => (B x : Set D)) m) (G : Fin n→Finset D)
    (hG : ∀ y,G y⊆B y) (hGne : ∀ y,(G y).Nonempty)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : Fin n} (hx : P.Occurs x) :
    (P.restrictedSolutions (fun y => {a | a.val∈G y})).Nonempty ↔
      ∃ c : (B x : Set D),(P.pinnedNonlinkedInput G x c).Solutions.Nonempty := by
  constructor
  · rintro ⟨a,ha,haG⟩
    refine ⟨a x,(P.pinnedNonlinkedInput_satisfiable_iff G hG hGne x (a x)).mpr ?_⟩
    have hroot : a x∈P.activeLinkedDomain x (a x) x := by
      rw [P.activeLinkedDomain_of_occurs x (a x) hx]
      exact P.mem_linkedDomain_self x (a x)
    have hC := P.solution_mem_activeLinkedDomain hpaths ha x (a x) hx hroot
    exact ⟨a,ha,fun y => ⟨hC y,haG y⟩⟩
  · rintro ⟨c,hc⟩
    obtain ⟨a,ha,hC⟩ := (P.pinnedNonlinkedInput_satisfiable_iff G hG hGne x c).mp hc
    exact ⟨a,ha,fun y => (hC y).2⟩

end ImpDichotomy.CSP.Heterogeneous
