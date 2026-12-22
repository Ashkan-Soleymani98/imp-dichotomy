import ImpDichotomy.CSP.PCProjectionForks

/-!
# Source8.23, actual PC-reduced instances

The remaining PC branch of the key-relation bridge theorem uses the
proved actual PC fork-reflection theorem.  The actual least covers,
key repairs, ambient missing tuple and bridge are all constructed by
the proved relation argument.  No supplied bridge, PC linkage or
fork-reflection premise is present in the public statement.
-/

namespace ImpDichotomy.CSP.Heterogeneous.KeyBridgeData

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
    [Fintype X] [DecidableEq X] [∀ x, Finite (A x)]
    {P : System X A m} [∀ r, DecidableEq (P.constraint r).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} {free : Finset X} {i j : free}

theorem pc_key_bridge (K : KeyBridgeData P w D free i j)
    (hP : ∀ r, (P.constraint r).Compatible w) (hw : ∀ x, IsSpecialWeakNearUnanimity (w x))
    (hk : 2 ≤ k) (hnc : ∀ x, NoProperCenter (w x))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf (IsPCSubuniverse (w x)) (D x)) :
    IsBridge K.left K.right (endpointBridge (projectRelation P.Solutions free) i j) ∧
      bridgeDiagonal (endpointBridge (projectRelation P.Solutions free) i j) =
        binaryProjection P.Solutions i.val j.val := by
  have hQS : projectRelation (relationInDomains P.Solutions D) free ⊆ projectRelation P.Solutions free := by
    rintro a ⟨s, hs, hsa⟩
    exact ⟨s, hs.1, hsa⟩
  have hBi := P.solutions_stableAt K.scope_injective i.val (congruencePairs K.left) K.left_stable
  have hBj := P.solutions_stableAt K.scope_injective j.val (congruencePairs K.right) K.right_stable
  have hreflect (r : free) (a : A r.val) (ha : a ∈ D r.val) (b : A r.val) (hb : b ∈ D r.val) :
      (a, b) ∈ coordinateFork (projectRelation P.Solutions free) r →
      (a, b) ∈ coordinateFork (projectRelation (relationInDomains P.Solutions D) free) r :=
    (P.pc_projection_fork_iff w hP hw hk K.ambient_subdirect D hD free r (hnc r.val)
      K.reduced_rectangular K.reduced_subdirect ha hb).mp
  have hB := restricted_key_bridge (fun x : free => w x.val) (fun x : free => D x.val)
    (projectRelation_closed w (System.solutions_closed hP) free)
    (projectRelation_subdirect K.ambient_subdirect free)
    (projected_in_domains P.Solutions D free) hQS i j K.distinct
    K.reduced_rectangular K.reduced_key K.left_irreducible K.right_irreducible
    (projectRelation_stableAt free i hBi) (projectRelation_stableAt free j hBj)
    (hreflect i) (hreflect j) K.left_tuple K.right_tuple K.left_mem K.right_mem
    K.left_alternative K.right_alternative K.left_failure K.right_failure
    K.left_cover_pair K.right_cover_pair
  exact ⟨hB, (endpointBridge_diagonal _ _ _).trans (binaryProjection_projectRelation P.Solutions free i j)⟩

end ImpDichotomy.CSP.Heterogeneous.KeyBridgeData
