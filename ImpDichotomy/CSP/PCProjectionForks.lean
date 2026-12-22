import ImpDichotomy.CSP.ForkBodyTuples
import ImpDichotomy.CSP.NonlinearKeyInstanceBridges

/-!
# Source8.13, the actual PC projection case

The doubled formula's complete original variables, individual PC domains,
preservation, original subdirectness and reduced diagonal witnesses are
all constructed.  The proved PC four-copy intersection gives linkage;
actual reduced rectangularity collapses that linkage to the desired
coordinate fork.  No PC linkage or fork-reflection premise remains.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {D : Type}

theorem PairLinked.mem_of_reflexive_at {R : Set (D × D)} {a b : D}
    (hrefl : (a, a) ∈ R) (hsym : ∀ x y, (x, y) ∈ R → (y, x) ∈ R)
    (htrans : ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R)
    (h : PairLinked R a b) : (a, b) ∈ R := by
  obtain ⟨last, hpath, hlast⟩ := h
  have hrel : (a, last) ∈ R := by
    clear hlast
    induction hpath with
    | refl => exact hrefl
    | @tail y z _ hyz ih =>
        obtain ⟨e, hye, hze⟩ := hyz
        exact htrans a y z ih (htrans y e z hye (hsym z e hze))
  exact htrans a last b hrel hlast

variable {X : Type} {A : X → Type} {k : ℕ}
    [Fintype X] [DecidableEq X] [∀ x, Finite (A x)]

set_option maxHeartbeats 1000000 in
theorem pc_projection_fork_iff
    (w : ∀ x, (Fin k → A x) → A x) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hk : 2 ≤ k) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (D : ∀ x, Set (A x))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w x)) (D x))
    (free : Finset X) (i : free) (hnc : NoProperCenter (w i.val))
    (hrect : RectangularAt (projectRelation (relationInDomains R D) free) i)
    (hred : ∀ a ∈ D i.val, ∃ s ∈ relationInDomains R D, s i.val = a)
    {a b : A i.val} (ha : a ∈ D i.val) (hb : b ∈ D i.val) :
    (a, b) ∈ coordinateFork (projectRelation R free) i ↔
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains R D) free) i := by
  constructor
  · intro hab
    have hmin : ∀ z, IsMinimalNonemptySubuniverseOf
        (IsPCSubuniverse (PCLink.bodyOperations (w i.val)
          (fun x : ForkBody.Variable free i => w (ForkBody.parent free i x)) z))
        (PCLink.bodyDomains (D i.val) (fun x : ForkBody.Variable free i => D (ForkBody.parent free i x)) z) := by
      intro z
      cases z with
      | none => exact hD i.val
      | some x => exact hD (ForkBody.parent free i x)
    have hlink := PCLink.reflexive_pc_pairLinked (hw i.val)
      (fun x : ForkBody.Variable free i => hw (ForkBody.parent free i x)) hk hnc
      (fun x : ForkBody.Variable free i => D (ForkBody.parent free i x)) hmin
      (ForkBody.doubled_closed w hR free i) (ForkBody.left_subdirect hsub free i)
      (ForkBody.body_subdirect hsub free i) ha hb
      (ForkBody.reduced_diagonal D free i hred ha) (ForkBody.reduced_diagonal D free i hred hb)
      ((ForkBody.ambient_fork_iff R free i a b).mpr hab)
      ((ForkBody.ambient_fork_iff R free i b a).mpr (coordinateFork_symm hab))
    have hset : reducedProjection (ForkBody.doubled R free i) (D i.val) (D i.val)
        (domainProduct (fun z => D (ForkBody.parent free i z))) =
        coordinateFork (projectRelation (relationInDomains R D) free) i := by
      ext p
      exact ForkBody.reduced_fork_iff R D free i p.1 p.2
    rw [hset] at hlink
    have hrefl : (a, a) ∈ coordinateFork (projectRelation (relationInDomains R D) free) i := by
      obtain ⟨s, hs, hsi⟩ := hred a ha
      refine ⟨restrictTuple free s, ⟨s, hs, rfl⟩, hsi, ?_⟩
      have heq : Function.update (restrictTuple free s) i a = restrictTuple free s := by
        rw [← hsi]
        exact Function.update_eq_self _ _
      rw [heq]
      exact ⟨s, hs, rfl⟩
    exact hlink.mem_of_reflexive_at hrefl (fun _ _ h => coordinateFork_symm h)
      (fun _ _ _ h h' => coordinateFork_trans hrect h h')
  · apply coordinateFork_mono
    rintro t ⟨s, hs, hst⟩
    exact ⟨s, hs.1, hst⟩

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
    [Fintype X] [DecidableEq X] [∀ x, Finite (A x)]

theorem System.pc_projection_fork_iff
    (P : System X A m) (w : ∀ x, (Fin k → A x) → A x)
    (hP : ∀ j, (P.constraint j).Compatible w) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hk : 2 ≤ k) (hsub : IsSubdirectRelation P.Solutions)
    (D : ∀ x, Set (A x))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w x)) (D x))
    (free : Finset X) (i : free) (hnc : NoProperCenter (w i.val))
    (hrect : IsRectangular (LinearTags.reducedBoundary P D free))
    (hred : IsSubdirectRelation (LinearTags.reducedBoundary P D free))
    {a b : A i.val} (ha : a ∈ D i.val) (hb : b ∈ D i.val) :
    (a, b) ∈ coordinateFork (projectRelation P.Solutions free) i ↔
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains P.Solutions D) free) i := by
  exact Relations.pc_projection_fork_iff w hw hk (System.solutions_closed hP) hsub D hD free i hnc
    ((typedRestriction_rectangular_iff _ (projected_in_domains P.Solutions D free) i).mp (hrect i))
    (restricted_project_subdirect_witness free hred i) ha hb

end ImpDichotomy.CSP.Heterogeneous
