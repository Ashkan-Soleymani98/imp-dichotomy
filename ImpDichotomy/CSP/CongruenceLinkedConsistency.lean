import ImpDichotomy.CSP.CongruenceLinkedDomains
import ImpDichotomy.CSP.LinkedDomainConsistency

/-! # Actual one-consistency and nonempty class intersections in Zhuk 9.4 -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x}

theorem System.activeCongruenceLinkedDomain_at_scope {x : X}
    (c : OperationCongruence (w x)) (a : A x) (j : Fin m) (i : (P.constraint j).Index) :
    P.activeCongruenceLinkedDomain c a ((P.constraint j).scope i) =
      P.congruenceLinkedDomain c a ((P.constraint j).scope i) :=
  P.activeCongruenceLinkedDomain_of_occurs c a ⟨⟨⟨j,i⟩,rfl⟩⟩

theorem System.IsOneConsistentOn.inter_activeCongruenceLinkedDomain
    {D : ∀ y, Set (A y)} (hD : P.IsOneConsistentOn D)
    {x : X} (c : OperationCongruence (w x)) (a : A x) :
    P.IsOneConsistentOn (fun y => D y ∩ P.activeCongruenceLinkedDomain c a y) := by
  intro j i b hb
  have hbC : b ∈ P.congruenceLinkedDomain c a ((P.constraint j).scope i) := by
    simpa only [P.activeCongruenceLinkedDomain_at_scope c a j i] using hb.2
  obtain ⟨t, ht, hcoh, htD, hti⟩ := hD j i b hb.1
  refine ⟨t, ht, hcoh, fun q => ⟨htD q, ?_⟩, hti⟩
  rw [P.activeCongruenceLinkedDomain_at_scope c a j q]
  exact P.congruenceLinkedDomain_mem_of_linked c a hbC
    ⟨.step j i q, t, ht, hcoh, hti, rfl⟩

theorem System.inter_activeCongruenceLinkedDomain_nonempty
    {D : ∀ y, Set (A y)} (hD : ∀ y, (D y).Nonempty) (hone : P.IsOneConsistentOn D)
    (hpaths : ∀ {y z}, P.Occurs y → P.Occurs z → Nonempty (ConstraintPath P y z))
    {x : X} (hx : P.Occurs x) (c : OperationCongruence (w x)) (a : A x) (ha : a ∈ D x) :
    ∀ y, (D y ∩ P.activeCongruenceLinkedDomain c a y).Nonempty := by
  intro y
  classical
  by_cases hy : P.Occurs y
  · obtain ⟨path⟩ := hpaths hx hy
    obtain ⟨b, hbD, hab⟩ := path.exists_domain_supported_endpoint hone a ha
    refine ⟨b, hbD, ?_⟩
    rw [P.activeCongruenceLinkedDomain_of_occurs c a hy]
    exact ⟨a, c.setoid.refl a, path, hab⟩
  · obtain ⟨b, hb⟩ := hD y
    exact ⟨b, hb, by simp only [System.activeCongruenceLinkedDomain, if_neg hy, Set.mem_univ]⟩

theorem System.activeCongruenceLinkedDomain_proper {x : X} (hx : P.Occurs x)
    (c : OperationCongruence (w x)) (hproper : c ≠ ⊤)
    (hc : ∀ b b', (b,b') ∈ P.LinkedPairs x x → c.setoid.r b b') (a : A x) :
    P.activeCongruenceLinkedDomain c a x ≠ Set.univ := by
  rw [P.activeCongruenceLinkedDomain_of_occurs c a hx, P.congruenceLinkedDomain_self c hc a]
  intro hfull
  apply hproper
  apply (OperationCongruence.eq_top_iff c).mpr
  intro b b'
  have hb : c.setoid.r a b := Eq.mp (congrArg (fun S : Set (A x) => b ∈ S) hfull.symm) (Set.mem_univ b)
  have hb' : c.setoid.r a b' := Eq.mp (congrArg (fun S : Set (A x) => b' ∈ S) hfull.symm) (Set.mem_univ b')
  exact c.setoid.trans (c.setoid.symm hb) hb'

end ImpDichotomy.CSP.Heterogeneous
