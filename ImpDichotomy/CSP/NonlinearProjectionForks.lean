import ImpDichotomy.CSP.CoordinateGrouping
import ImpDichotomy.CSP.CrucialInstances
import ImpDichotomy.CSP.LinearKeyInstanceBridges

/-!
# Source 8.13 for actual absorbing and central projections

Coordinate grouping and its fork equalities are proved from actual full
tuple witnesses.  The structural product certificates, source8.7 and
actual reduced rectangularity then prove fork restriction commutes with
projection.  Native finite-system corollaries use actual constraint
preservation and actual reduced subtype subdirectness/rectangularity.
Minimality is not needed once reduced subdirectness is given.  The PC
case is separate and is not claimed here.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {I : Type} {A : I → Type} {k : ℕ}

theorem domainProduct_absorbsWith (w : ∀ i, (Fin k → A i) → A i)
    (D : ∀ i, Set (A i)) (term : AlgebraTerm k (Fin 2))
    (ht : ∀ i, AbsorbsWith (w i) Set.univ (D i) term) :
    AbsorbsWith (Relations.productOperation w) Set.univ (domainProduct D) term := by
  intro a _ q hq i
  rw [Relations.eval_productOperation]
  exact ht i (fun p => a p i) (fun _ => Set.mem_univ _) q (fun p hp => hq p hp i)

end ImpDichotomy.CSP.AlgebraicReductions

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {k : ℕ} [DecidableEq X]

theorem absorbing_projection_fork_iff
    (w : ∀ x, (Fin k → A x) → A x) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (productOperation w) R) (D : ∀ x, Set (A x))
    (hD : ∀ x, IsSubuniverse (w x) (D x)) (term : AlgebraTerm k (Fin 2))
    (ht : ∀ x, AbsorbsWith (w x) Set.univ (D x) term)
    (free : Finset X) (i : free) (hw : IsIdempotent (w i.val))
    (hrect : RectangularAt (projectRelation (relationInDomains R D) free) i)
    (hred : ∀ a ∈ D i.val, ∃ s ∈ relationInDomains R D, s i.val = a)
    {a b : A i.val} (ha : a ∈ D i.val) (hb : b ∈ D i.val) :
    (a, b) ∈ coordinateFork (projectRelation R free) i ↔
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains R D) free) i := by
  rw [← CoordinateGrouping.commonFork_iff R free i,
    ← CoordinateGrouping.reducedFork_iff R D free i]
  apply binaryAbsorbing_commonFork_iff hw (hD i.val)
    (domainProduct_closed _ _ (fun x : CoordinateGrouping.Other free i => hD x.val))
    (domainProduct_closed _ _ (fun x : CoordinateGrouping.Internal free => hD x.val)) term
    (domainProduct_absorbsWith _ _ term (fun x : CoordinateGrouping.Other free i => ht x.val))
    (domainProduct_absorbsWith _ _ term (fun x : CoordinateGrouping.Internal free => ht x.val))
    (CoordinateGrouping.closed w hR free i) (CoordinateGrouping.reduced_support R D free i hred)
    ?_ ha hb
  intro x y z hxy hyz
  apply (CoordinateGrouping.reducedFork_iff R D free i x z).mpr
  exact coordinateFork_trans hrect
    ((CoordinateGrouping.reducedFork_iff R D free i x y).mp hxy)
    ((CoordinateGrouping.reducedFork_iff R D free i y z).mp hyz)

theorem central_projection_fork_iff [Fintype X] [∀ x, Finite (A x)]
    (w : ∀ x, (Fin k → A x) → A x) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (productOperation w) R) (hk : 2 ≤ k) (D : ∀ x, Set (A x))
    (hD : ∀ x, IsCenter (w x) (D x)) (hne : ∀ x, (D x).Nonempty)
    (free : Finset X) (i : free)
    (hrect : RectangularAt (projectRelation (relationInDomains R D) free) i)
    (hred : ∀ a ∈ D i.val, ∃ s ∈ relationInDomains R D, s i.val = a)
    {a b : A i.val} (ha : a ∈ D i.val) (hb : b ∈ D i.val) :
    (a, b) ∈ coordinateFork (projectRelation R free) i ↔
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains R D) free) i := by
  rw [← CoordinateGrouping.commonFork_iff R free i,
    ← CoordinateGrouping.reducedFork_iff R D free i]
  apply central_commonFork_iff (hD i.val).1.1.1 hk (hD i.val).closed
    (domainProduct_center _ _ (fun x : CoordinateGrouping.Other free i => hD x.val)
      (fun x => hne x.val))
    (domainProduct_center _ _ (fun x : CoordinateGrouping.Internal free => hD x.val)
      (fun x => hne x.val))
    (CoordinateGrouping.closed w hR free i) (CoordinateGrouping.reduced_support R D free i hred)
    ?_ ha hb
  intro x y z hxy hyz
  apply (CoordinateGrouping.reducedFork_iff R D free i x z).mpr
  exact coordinateFork_trans hrect
    ((CoordinateGrouping.reducedFork_iff R D free i x y).mp hxy)
    ((CoordinateGrouping.reducedFork_iff R D free i y z).mp hyz)

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]

theorem System.absorbing_projection_fork_iff
    (P : System X A m) (w : ∀ x, (Fin k → A x) → A x)
    (hP : ∀ j, (P.constraint j).Compatible w) (hw : ∀ x, IsIdempotent (w x))
    (D : ∀ x, Set (A x)) (hD : ∀ x, IsSubuniverse (w x) (D x))
    (term : AlgebraTerm k (Fin 2)) (ht : ∀ x, AbsorbsWith (w x) Set.univ (D x) term)
    (free : Finset X) (i : free)
    (hrect : IsRectangular (LinearTags.reducedBoundary P D free))
    (hred : IsSubdirectRelation (LinearTags.reducedBoundary P D free))
    {a b : A i.val} (ha : a ∈ D i.val) (hb : b ∈ D i.val) :
    (a, b) ∈ coordinateFork (projectRelation P.Solutions free) i ↔
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains P.Solutions D) free) i := by
  exact Relations.absorbing_projection_fork_iff w (System.solutions_closed hP) D hD term ht free i (hw i.val)
    ((typedRestriction_rectangular_iff _ (projected_in_domains P.Solutions D free) i).mp (hrect i))
    (restricted_project_subdirect_witness free hred i) ha hb

theorem System.central_projection_fork_iff [Fintype X] [∀ x, Finite (A x)]
    (P : System X A m) (w : ∀ x, (Fin k → A x) → A x)
    (hP : ∀ j, (P.constraint j).Compatible w) (hk : 2 ≤ k)
    (D : ∀ x, Set (A x)) (hD : ∀ x, IsCenter (w x) (D x)) (hne : ∀ x, (D x).Nonempty)
    (free : Finset X) (i : free)
    (hrect : IsRectangular (LinearTags.reducedBoundary P D free))
    (hred : IsSubdirectRelation (LinearTags.reducedBoundary P D free))
    {a b : A i.val} (ha : a ∈ D i.val) (hb : b ∈ D i.val) :
    (a, b) ∈ coordinateFork (projectRelation P.Solutions free) i ↔
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains P.Solutions D) free) i := by
  exact Relations.central_projection_fork_iff w (System.solutions_closed hP) hk D hD hne free i
    ((typedRestriction_rectangular_iff _ (projected_in_domains P.Solutions D free) i).mp (hrect i))
    (restricted_project_subdirect_witness free hred i) ha hb

end ImpDichotomy.CSP.Heterogeneous
