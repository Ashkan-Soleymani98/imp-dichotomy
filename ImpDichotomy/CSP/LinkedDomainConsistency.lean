import ImpDichotomy.CSP.NativeDomainRestrictions
import ImpDichotomy.CSP.CoordinateFamilyRestrictions

/-!
# One-consistency inside actual linked components

The supporting row of a current value stays in its linked component:
every pair of positions in that coherent row is a literal one-step path.
This is the actual one-consistency argument at Zhuk 9.7, line 2404.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}

theorem System.oneConsistentOn_univ_of_pathCycle (hcycle : P.IsPathCycleConsistent) :
    P.IsOneConsistentOn (fun _ => Set.univ) := by
  intro j i a _
  obtain ⟨t, ht, hcoh, hti, _⟩ := hcycle _ a (.step j i i)
  exact ⟨t, ht, hcoh, fun _ => trivial, hti⟩

theorem System.row_mem_linkedDomain (x : X) (c : A x) (j : Fin m)
    {t : ∀ i, A ((P.constraint j).scope i)} (ht : t ∈ (P.constraint j).relation)
    (hcoh : (P.constraint j).CoherentTuple t) (i : (P.constraint j).Index)
    (hi : t i ∈ P.linkedDomain x c ((P.constraint j).scope i)) :
    ∀ q, t q ∈ P.linkedDomain x c ((P.constraint j).scope q) := by
  intro q
  exact P.linkedPairs_trans hi ⟨ConstraintPath.step j i q, t, ht, hcoh, rfl, rfl⟩

theorem ConstraintPath.exists_domain_supported_endpoint {D : ∀ x, Set (A x)}
    (hD : P.IsOneConsistentOn D) {x y : X} (path : ConstraintPath P x y)
    (a : A x) (ha : a ∈ D x) : ∃ b ∈ D y, path.Supports a b := by
  induction path with
  | nil => exact ⟨a, ha, rfl⟩
  | transport h =>
      refine ⟨castValue h a, ?_, rfl⟩
      cases h
      exact ha
  | step j i i' =>
      obtain ⟨t, ht, hcoh, htD, hti⟩ := hD j i a ha
      exact ⟨t i', htD i', t, ht, hcoh, hti, rfl⟩
  | append p q ihp ihq =>
      obtain ⟨b, hb, hab⟩ := ihp a ha
      obtain ⟨c, hc, hbc⟩ := ihq b hb
      exact ⟨c, hc, b, hab, hbc⟩

theorem System.IsOneConsistentOn.inter_linkedDomain {D : ∀ x, Set (A x)}
    (hD : P.IsOneConsistentOn D) (x : X) (c : A x) :
    P.IsOneConsistentOn (fun y => D y ∩ P.linkedDomain x c y) := by
  intro j i a ha
  obtain ⟨t, ht, hcoh, htD, hti⟩ := hD j i a ha.1
  refine ⟨t, ht, hcoh, ?_, hti⟩
  intro q
  refine ⟨htD q, P.linkedPairs_trans ha.2 ?_⟩
  exact ⟨ConstraintPath.step j i q, t, ht, hcoh, hti, rfl⟩

theorem System.IsOneConsistentOn.inter_linkedDomain_nonempty {D : ∀ x, Set (A x)}
    (hD : P.IsOneConsistentOn D) (x : X) (c : A x) (hc : c ∈ D x)
    (hpaths : ∀ y, Nonempty (ConstraintPath P x y)) :
    ∀ y, (D y ∩ P.linkedDomain x c y).Nonempty := by
  intro y
  obtain ⟨path⟩ := hpaths y
  obtain ⟨b, hb, hcb⟩ := path.exists_domain_supported_endpoint hD c hc
  exact ⟨b, hb, path, hcb⟩

theorem System.linkedDomain_proper_of_unlinked_pair {x : X} {a b : A x}
    (hab : (a, b) ∉ P.LinkedPairs x x) (c : A x) : P.linkedDomain x c x ≠ Set.univ := by
  intro hfull
  have ha : a ∈ P.linkedDomain x c x := hfull.symm ▸ Set.mem_univ a
  have hb : b ∈ P.linkedDomain x c x := hfull.symm ▸ Set.mem_univ b
  exact hab (P.linkedPairs_trans (P.linkedPairs_symm ha) hb)

theorem System.IsOneConsistentOn.central_family_in_linkedDomains
    {w : ∀ x, (Fin r → A x) → A x} [∀ x, Finite (A x)]
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    (hw : ∀ x, IsIdempotent (w x)) {D : ∀ x, Set (A x)}
    (hD : P.IsOneConsistentOn D) (hcenter : UniformStructuralFamily .central w D)
    (x : X) (c : A x) (hc : c ∈ D x)
    (hpaths : ∀ y, Nonempty (ConstraintPath P x y)) :
    UniformStructuralFamily .central
      (fun y => restrictedOperation (P.linkedDomain_closed hP hr hcycle hw x c y))
      (fun y => {d : P.linkedDomain x c y | d.val ∈ D y}) := by
  apply hcenter.restrict_central
  intro y
  obtain ⟨b, hbD, hbC⟩ := hD.inter_linkedDomain_nonempty x c hc hpaths y
  exact ⟨b, hbC, hbD⟩

end ImpDichotomy.CSP.Heterogeneous
