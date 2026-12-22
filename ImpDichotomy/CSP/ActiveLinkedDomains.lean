import ImpDichotomy.CSP.CrucialVariablePaths
import ImpDichotomy.CSP.LinkedDomainConsistency

/-!
# A proper linked-component restriction with unused variables retained

For occurring variables take the actual linked component of one chosen
value. Unused variables keep their whole carrier. Cruciality supplies all
required variable paths, so current reduction intersections are nonempty
and one-consistent without an additional reachability assumption.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}

noncomputable def System.activeLinkedDomain (P : System X A m) (x : X) (c : A x) (y : X) : Set (A y) := by
  classical
  exact if P.Occurs y then P.linkedDomain x c y else Set.univ

theorem System.activeLinkedDomain_of_occurs (P : System X A m) (x : X) (c : A x)
    {y : X} (hy : P.Occurs y) : P.activeLinkedDomain x c y = P.linkedDomain x c y := by
  classical
  exact if_pos hy

theorem System.activeLinkedDomain_at_scope (P : System X A m) (x : X) (c : A x)
    (j : Fin m) (i : (P.constraint j).Index) :
    P.activeLinkedDomain x c ((P.constraint j).scope i) = P.linkedDomain x c ((P.constraint j).scope i) :=
  P.activeLinkedDomain_of_occurs x c ⟨⟨⟨j, i⟩, rfl⟩⟩

theorem System.activeLinkedDomain_closed [∀ x, Finite (A x)]
    {w : ∀ x, (Fin r → A x) → A x} (hP : P.PreservedBy w) (hr : 0 < r)
    (hcycle : P.IsPathCycleConsistent) (hw : ∀ x, IsIdempotent (w x))
    (x : X) (c : A x) (y : X) : IsSubuniverse (w y) (P.activeLinkedDomain x c y) := by
  classical
  unfold System.activeLinkedDomain
  split_ifs
  · exact P.linkedDomain_closed hP hr hcycle hw x c y
  · exact isSubuniverse_univ _

theorem System.IsOneConsistentOn.inter_activeLinkedDomain {D : ∀ x, Set (A x)}
    (hD : P.IsOneConsistentOn D) (x : X) (c : A x) :
    P.IsOneConsistentOn (fun y => D y ∩ P.activeLinkedDomain x c y) := by
  intro j i a ha
  have hi : a ∈ D ((P.constraint j).scope i) ∩ P.linkedDomain x c ((P.constraint j).scope i) := by
    simpa only [P.activeLinkedDomain_at_scope x c j i] using ha
  obtain ⟨t, ht, hcoh, htD, hti⟩ := hD.inter_linkedDomain x c j i a hi
  exact ⟨t, ht, hcoh, fun q => by
    simpa only [P.activeLinkedDomain_at_scope x c j q] using htD q, hti⟩

theorem System.IsCrucial.inter_activeLinkedDomain_nonempty
    [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin r → A x) → A x} {D : ∀ x, Set (A x)}
    (hcr : P.IsCrucial w D) (hD : ∀ y, (D y).Nonempty) (hone : P.IsOneConsistentOn D)
    (x : X) (hx : P.Occurs x) (c : A x) (hc : c ∈ D x) :
    ∀ y, (D y ∩ P.activeLinkedDomain x c y).Nonempty := by
  classical
  intro y
  by_cases hy : P.Occurs y
  · obtain ⟨path⟩ := hcr.path_between_occurring hx hy
    obtain ⟨b, hb, hcb⟩ := path.exists_domain_supported_endpoint hone c hc
    exact ⟨b, hb, (P.activeLinkedDomain_of_occurs x c hy).symm ▸ ⟨path, hcb⟩⟩
  · obtain ⟨b, hb⟩ := hD y
    exact ⟨b, hb, by simp only [System.activeLinkedDomain, if_neg hy, Set.mem_univ]⟩

theorem System.activeLinkedDomain_proper_of_unlinked_pair {x : X} (hx : P.Occurs x)
    {a b : A x} (hab : (a, b) ∉ P.LinkedPairs x x) (c : A x) :
    P.activeLinkedDomain x c x ≠ Set.univ := by
  rw [P.activeLinkedDomain_of_occurs x c hx]
  exact P.linkedDomain_proper_of_unlinked_pair hab c

end ImpDichotomy.CSP.Heterogeneous
