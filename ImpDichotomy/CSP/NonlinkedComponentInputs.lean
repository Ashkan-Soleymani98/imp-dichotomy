import ImpDichotomy.CSP.LinkedComponentProfileDescent
import ImpDichotomy.CSP.NativeRestrictedSubdirectCompleteness

/-!
# Literal linked-component recursive inputs and exact satisfiability

The input retains every original constraint, including nullaries, and
removes only unused declarations. Every actual solution lies in the
component of its value at a chosen occurring root. Conversely, solutions
of the pruned component extend over the explicitly nonempty unused
original domains. No subdirect-solution or recursive-solver premise occurs.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {B : X→Finset D} {m : ℕ}

noncomputable def System.nonlinkedComponentInput
    (P : System X (fun x => (B x : Set D)) m) (x : X) (c : (B x : Set D)) :
    ScopedInstance X D :=
  P.toScoped.pruneUnused.withDomains (P.activeLinkedFiniteDomains x c)

theorem System.activeLinkedFiniteDomains_nonempty_of_paths
    (P : System X (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    (hne : ∀ y,(B y).Nonempty)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) (c : (B x : Set D)) :
    ∀ y,(P.activeLinkedFiniteDomains x c y).Nonempty := by
  classical
  intro y
  by_cases hy : P.Occurs y
  · obtain ⟨path⟩ := hpaths hx hy
    obtain ⟨b,_,hcb⟩ := path.exists_domain_supported_endpoint
      (System.oneConsistentOn_univ_of_pathCycle hcycle) c (Set.mem_univ _)
    refine ⟨b.val,(P.mem_activeLinkedFiniteDomains_iff x c y b).mpr ?_⟩
    rw [P.activeLinkedDomain_of_occurs x c hy]
    exact ⟨path,hcb⟩
  · obtain ⟨b,hb⟩ := hne y
    refine ⟨b,(P.mem_activeLinkedFiniteDomains_iff x c y ⟨b,hb⟩).mpr ?_⟩
    simp only [System.activeLinkedDomain,if_neg hy,Set.mem_univ]

theorem System.nonlinkedComponentInput_satisfiable_iff
    (P : System X (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    (hne : ∀ y,(B y).Nonempty)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) (c : (B x : Set D)) :
    (P.nonlinkedComponentInput x c).Solutions.Nonempty ↔
      (P.restrictedSolutions (P.activeLinkedDomain x c)).Nonempty := by
  let C := P.activeLinkedFiniteDomains x c
  have hCne : (P.toScoped.withDomains C).NonemptyDomains :=
    fun y _ => P.activeLinkedFiniteDomains_nonempty_of_paths hcycle hne hpaths hx c y
  change (P.toScoped.withDomains C).pruneUnused.Solutions.Nonempty ↔ _
  rw [←(P.toScoped.withDomains C).solutions_nonempty_iff_pruneUnused hCne]
  rw [P.toScoped_withDomains_solutions_nonempty_iff C (P.activeLinkedFiniteDomains_subset x c)]
  constructor
  · rintro ⟨a,ha,haC⟩
    exact ⟨a,ha,fun y => (P.mem_activeLinkedFiniteDomains_iff x c y (a y)).mp (haC y)⟩
  · rintro ⟨a,ha,haC⟩
    exact ⟨a,ha,fun y => (P.mem_activeLinkedFiniteDomains_iff x c y (a y)).mpr (haC y)⟩

theorem System.satisfiable_iff_exists_nonlinkedComponentInput
    (P : System X (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    (hne : ∀ y,(B y).Nonempty)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) :
    P.Solutions.Nonempty ↔ ∃ c : (B x : Set D),(P.nonlinkedComponentInput x c).Solutions.Nonempty := by
  constructor
  · rintro ⟨a,ha⟩
    apply Exists.intro (a x)
    apply (P.nonlinkedComponentInput_satisfiable_iff hcycle hne hpaths hx (a x)).mpr
    have hroot : a x∈P.activeLinkedDomain x (a x) x := by
      rw [P.activeLinkedDomain_of_occurs x (a x) hx]
      exact P.mem_linkedDomain_self x (a x)
    exact ⟨a,ha,P.solution_mem_activeLinkedDomain hpaths ha x (a x) hx hroot⟩
  · rintro ⟨c,hc⟩
    obtain ⟨a,ha,_⟩ := (P.nonlinkedComponentInput_satisfiable_iff hcycle hne hpaths hx c).mp hc
    exact ⟨a,ha⟩

end ImpDichotomy.CSP.Heterogeneous
