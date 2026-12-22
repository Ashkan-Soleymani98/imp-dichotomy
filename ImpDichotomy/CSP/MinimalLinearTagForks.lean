import ImpDichotomy.CSP.LinearTagSystems
import ImpDichotomy.CSP.LinearClassPresentation

/-!
# Source 8.14 for the constructed Omega instance

Minimal nonempty linear domains are proved to be actual linear-kernel
classes.  Thus the finite system constructed by `LinearTags.system`
has exactly the restricted boundary forks of the original instance.
The hypotheses are actual compatibility, WNU, reduced rectangularity,
and reduced subdirectness at the tested coordinate; no fork reflection,
tagging-correctness, or global solver principle is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.LinearTags

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
    [Fintype X] [DecidableEq X] [∀ x, Finite (A x)]

omit [Fintype X] [DecidableEq X] in
theorem exists_linearClassDomains
    (w : ∀ x, (Fin k → A x) → A x) (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    (D : ∀ x, Set (A x))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w x)) (D x)) :
    ∃ base : ∀ x, A x, D = linearClassDomains w base := by
  classical
  have hx (x : X) : ∃ a ∈ D x, D x = {b | (linearKernel (w x)).setoid.r a b} :=
    minimal_nonempty_linear_is_kernel_class (hw x).1 hk (hD x)
  choose base _ hbase using hx
  exact ⟨base, funext hbase⟩

theorem boundary_fork_iff
    (P : System X A m) (w : ∀ x, (Fin k → A x) → A x)
    (hP : ∀ j, (P.constraint j).Compatible w)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    (D : ∀ x, Set (A x))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w x)) (D x))
    (free : Finset X) (i : free)
    (hrect : RectangularAt (projectRelation (relationInDomains P.Solutions D) free) i)
    (hsub : ∀ a ∈ D i.val, ∃ s ∈ relationInDomains P.Solutions D, s i.val = a)
    {a b : A i.val} (ha : a ∈ D i.val) (hb : b ∈ D i.val) :
    (a, b) ∈ coordinateFork (boundaryRelation P free w) i.val ↔
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains P.Solutions D) free) i := by
  obtain ⟨base, hbase⟩ := exists_linearClassDomains w hw hk D hD
  rw [hbase] at hrect hsub ha hb ⊢
  rw [boundaryRelation_eq]
  exact linearTaggedFork_iff w hw hk (System.solutions_closed hP) free base i hrect hsub ha hb

end ImpDichotomy.CSP.Heterogeneous.LinearTags
