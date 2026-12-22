import ImpDichotomy.CSP.NonlinkedCrucialFiniteReductions
import ImpDichotomy.CSP.ActiveDomainProfiles

/-! # Every occurring domain in a proper linked component shrinks

A full component at a reachable variable would, by an actual path and
its reversal, make the root component full. Thus every occurring domain
shrinks in the connected crucial nonlinked case. The exact active-domain
rank is consequently below the original rank, independently of how many
unused declarations or copies were present.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X : Type} {A : X → Type} {m : ℕ} {P : System X A m}

theorem System.linkedDomain_proper_of_reachable
    (hcycle : P.IsPathCycleConsistent) {x y : X} (path : ConstraintPath P x y)
    (c : A x) (hroot : P.linkedDomain x c x≠Set.univ) :
    P.linkedDomain x c y≠Set.univ := by
  intro hfull
  apply hroot
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨b,hab,_⟩ := hcycle x a (path.append path.reverse)
  have hcb : b∈P.linkedDomain x c y := hfull.symm ▸ Set.mem_univ b
  exact P.linkedPairs_trans hcb (P.linkedPairs_symm ⟨path,hab⟩)

variable [Fintype X] [DecidableEq X] {D : Type} [Fintype D] [DecidableEq D]
  {B : X → Finset D}

theorem System.activeLinkedFiniteDomains_proper_of_reachable
    (P : System X (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    {x y : X} (hx : P.Occurs x) (hy : P.Occurs y) (path : ConstraintPath P x y)
    {a b : (B x : Set D)} (hab : (a,b)∉P.LinkedPairs x x) (c : (B x : Set D)) :
    P.activeLinkedFiniteDomains x c y≠B y := by
  intro heq
  apply P.linkedDomain_proper_of_reachable hcycle path c
    (P.linkedDomain_proper_of_unlinked_pair hab c)
  apply Set.eq_univ_of_forall
  intro d
  have hd : d.val∈P.activeLinkedFiniteDomains x c y := heq.symm ▸ d.property
  have hmem := (P.mem_activeLinkedFiniteDomains_iff x c y d).mp hd
  rwa [P.activeLinkedDomain_of_occurs x c hy] at hmem

theorem System.activeLinkedFiniteDomains_active_rank_lt
    (P : System X (fun x => (B x : Set D)) m) (hcycle : P.IsPathCycleConsistent)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) {a b : (B x : Set D)}
    (hab : (a,b)∉P.LinkedPairs x x) (c : (B x : Set D)) :
    DomainProfile.domainRank P.toScoped.pruneUnused.vars (P.activeLinkedFiniteDomains x c) <
      DomainProfile.domainRank P.toScoped.vars B := by
  apply P.toScoped.domainRank_active_lt_of_all_occurring_proper B (P.activeLinkedFiniteDomains x c)
    (P.activeLinkedFiniteDomains_subset x c)
  · exact ⟨x,(P.toScoped_occurs_iff x).mpr hx⟩
  · intro y hy
    have hy' := (P.toScoped_occurs_iff y).mp hy
    obtain ⟨path⟩ := hpaths hx hy'
    exact P.activeLinkedFiniteDomains_proper_of_reachable hcycle hx hy' path hab c

end ImpDichotomy.CSP.Heterogeneous
