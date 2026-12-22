import ImpDichotomy.CSP.LinkedComponentProfileDescent
import ImpDichotomy.CSP.MaximalClassReduction

/-! # Proper root congruence classes shrink every reachable active carrier -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}
  {w : ∀ x,(Fin r → A x) → A x}

theorem System.congruenceLinkedDomain_proper_of_reachable
    (hcycle : P.IsPathCycleConsistent) {x y : X} (path : ConstraintPath P x y)
    (c : OperationCongruence (w x)) (hcproper : c≠⊤)
    (hc : ∀ a b,(a,b)∈P.LinkedPairs x x → c.setoid.r a b) (a : A x) :
    P.congruenceLinkedDomain c a y≠Set.univ := by
  intro hfull
  have hclass : ∀ b,c.setoid.r a b := by
    intro b
    obtain ⟨d,hbd,_⟩ := hcycle x b (path.append path.reverse)
    have hd : d∈P.congruenceLinkedDomain c a y := hfull.symm ▸ Set.mem_univ d
    obtain ⟨a',haa',ha'd⟩ := hd
    exact c.setoid.trans haa' (hc a' b (P.linkedPairs_trans ha'd (P.linkedPairs_symm ⟨path,hbd⟩)))
  apply hcproper
  apply (OperationCongruence.eq_top_iff c).mpr
  intro b d
  exact c.setoid.trans (c.setoid.symm (hclass b)) (hclass d)

variable [Fintype X] [DecidableEq X] {D : Type} [Fintype D] [DecidableEq D]
  {u : (Fin r → D) → D} {B : ClosedDomains (X := X) u}

theorem System.congruenceComponent_active_rank_lt
    (P : System X (fun x => (B.domains x : Set D)) m)
    (hcycle : P.IsPathCycleConsistent)
    (hpaths : ∀ {y z},P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) (c : OperationCongruence (B.operation x)) (hcproper : c≠⊤)
    (hc : ∀ a b,(a,b)∈P.LinkedPairs x x → c.setoid.r a b) (a : (B.domains x : Set D))
    (hE : ∀ y,IsSubuniverse (B.operation y) (P.activeCongruenceLinkedDomain c a y)) :
    DomainProfile.domainRank P.toScoped.pruneUnused.vars
      (B.ofRelativeFamily (P.activeCongruenceLinkedDomain c a) hE).domains <
      DomainProfile.domainRank P.toScoped.vars B.domains := by
  classical
  let C := B.ofRelativeFamily (P.activeCongruenceLinkedDomain c a) hE
  apply P.toScoped.domainRank_active_lt_of_all_occurring_proper B.domains C.domains
    (B.ofRelativeFamily_subset _ hE)
  · exact ⟨x,(P.toScoped_occurs_iff x).mpr hx⟩
  · intro y hy heq
    have hy' := (P.toScoped_occurs_iff y).mp hy
    obtain ⟨path⟩ := hpaths hx hy'
    apply P.congruenceLinkedDomain_proper_of_reachable hcycle path c hcproper hc a
    apply Set.eq_univ_of_forall
    intro b
    have hbC : b∈B.relative C y := by
      change b.val∈C.domains y
      rw [heq]
      exact b.property
    have hrel := B.relative_ofRelativeFamily (P.activeCongruenceLinkedDomain c a) hE y
    have hbE : b∈P.activeCongruenceLinkedDomain c a y :=
      Eq.mp (congrArg (fun S : Set (B.domains y : Set D) => b∈S) hrel) hbC
    rwa [P.activeCongruenceLinkedDomain_of_occurs c a hy'] at hbE

end ImpDichotomy.CSP.Heterogeneous
