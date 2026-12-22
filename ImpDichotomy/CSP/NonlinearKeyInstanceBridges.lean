import ImpDichotomy.CSP.RestrictedKeyBridges
import ImpDichotomy.CSP.NonlinearProjectionForks

/-!
# Source 8.23, actual absorbing and central instances

`KeyBridgeData` contains the literal source data: original subdirectness,
normalized tables, actual table stability under irreducible congruences,
the reduced subdirect key rectangular relation, and its two specified
coordinate failures in the actual least stable covers.  It contains no
bridge, fork reflection, linking rule, or domain-presentation premise.
Both public theorems discharge reflection by the proved reduction-specific
source8.13 and construct the actual original-projection endpoint bridge.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X] [∀ x, Finite (A x)]

structure KeyBridgeData (P : System X A m) [∀ r, DecidableEq (P.constraint r).Index]
    (w : ∀ x, (Fin k → A x) → A x) (D : ∀ x, Set (A x)) (free : Finset X) (i j : free) where
  distinct : i ≠ j
  ambient_subdirect : IsSubdirectRelation P.Solutions
  scope_injective : ∀ r, Function.Injective (P.constraint r).scope
  reduced_rectangular : IsRectangular (LinearTags.reducedBoundary P D free)
  reduced_subdirect : IsSubdirectRelation (LinearTags.reducedBoundary P D free)
  reduced_key : IsKey (LinearTags.reducedBoundary P D free)
  left : OperationCongruence (w i.val)
  right : OperationCongruence (w j.val)
  left_irreducible : IsIrreducibleCongruence left
  right_irreducible : IsIrreducibleCongruence right
  left_stable : ∀ r, ∀ ℓ : (P.constraint r).Index, ∀ e : (P.constraint r).scope ℓ = i.val,
    StableAt (P.constraint r).relation ℓ {p | (castValue e p.1, castValue e p.2) ∈ congruencePairs left}
  right_stable : ∀ r, ∀ ℓ : (P.constraint r).Index, ∀ e : (P.constraint r).scope ℓ = j.val,
    StableAt (P.constraint r).relation ℓ {p | (castValue e p.1, castValue e p.2) ∈ congruencePairs right}
  left_tuple : ∀ x : free, D x.val
  right_tuple : ∀ x : free, D x.val
  left_mem : left_tuple ∈ LinearTags.reducedBoundary P D free
  right_mem : right_tuple ∈ LinearTags.reducedBoundary P D free
  left_alternative : D i.val
  right_alternative : D j.val
  left_failure : Function.update left_tuple i left_alternative ∉ LinearTags.reducedBoundary P D free
  right_failure : Function.update right_tuple j right_alternative ∉ LinearTags.reducedBoundary P D free
  left_cover_pair : ((left_tuple i).val, left_alternative.val) ∈ chosenStableCover left_irreducible
  right_cover_pair : ((right_tuple j).val, right_alternative.val) ∈ chosenStableCover right_irreducible

namespace KeyBridgeData

variable {P : System X A m} [∀ r, DecidableEq (P.constraint r).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} {free : Finset X} {i j : free}

private theorem construct_bridge (K : KeyBridgeData P w D free i j)
    (hP : ∀ r, (P.constraint r).Compatible w)
    (hreflecti : ∀ a ∈ D i.val, ∀ b ∈ D i.val,
      (a, b) ∈ coordinateFork (projectRelation P.Solutions free) i →
        (a, b) ∈ coordinateFork (projectRelation (relationInDomains P.Solutions D) free) i)
    (hreflectj : ∀ a ∈ D j.val, ∀ b ∈ D j.val,
      (a, b) ∈ coordinateFork (projectRelation P.Solutions free) j →
        (a, b) ∈ coordinateFork (projectRelation (relationInDomains P.Solutions D) free) j) :
    IsBridge K.left K.right (endpointBridge (projectRelation P.Solutions free) i j) ∧
      bridgeDiagonal (endpointBridge (projectRelation P.Solutions free) i j) =
        binaryProjection P.Solutions i.val j.val := by
  have hQS : projectRelation (relationInDomains P.Solutions D) free ⊆ projectRelation P.Solutions free := by
    rintro a ⟨s, hs, hsa⟩
    exact ⟨s, hs.1, hsa⟩
  have hBi := P.solutions_stableAt K.scope_injective i.val (congruencePairs K.left) K.left_stable
  have hBj := P.solutions_stableAt K.scope_injective j.val (congruencePairs K.right) K.right_stable
  have hB := restricted_key_bridge (fun x : free => w x.val) (fun x : free => D x.val)
    (projectRelation_closed w (System.solutions_closed hP) free)
    (projectRelation_subdirect K.ambient_subdirect free)
    (projected_in_domains P.Solutions D free) hQS i j K.distinct
    K.reduced_rectangular K.reduced_key K.left_irreducible K.right_irreducible
    (projectRelation_stableAt free i hBi) (projectRelation_stableAt free j hBj)
    hreflecti hreflectj K.left_tuple K.right_tuple K.left_mem K.right_mem
    K.left_alternative K.right_alternative K.left_failure K.right_failure
    K.left_cover_pair K.right_cover_pair
  exact ⟨hB, (endpointBridge_diagonal _ _ _).trans (binaryProjection_projectRelation P.Solutions free i j)⟩

theorem absorbing_key_bridge (K : KeyBridgeData P w D free i j)
    (hP : ∀ r, (P.constraint r).Compatible w) (hw : ∀ x, IsIdempotent (w x))
    (hD : ∀ x, BinaryAbsorbs (w x) Set.univ (D x)) (term : AlgebraTerm k (Fin 2))
    (ht : ∀ x, AbsorbsWith (w x) Set.univ (D x) term) :
    IsBridge K.left K.right (endpointBridge (projectRelation P.Solutions free) i j) ∧
      bridgeDiagonal (endpointBridge (projectRelation P.Solutions free) i j) =
        binaryProjection P.Solutions i.val j.val := by
  apply construct_bridge K hP
  · intro a ha b hb hab
    exact (P.absorbing_projection_fork_iff w hP hw D (fun x => (hD x).closed) term ht free i
      K.reduced_rectangular K.reduced_subdirect ha hb).mp hab
  · intro a ha b hb hab
    exact (P.absorbing_projection_fork_iff w hP hw D (fun x => (hD x).closed) term ht free j
      K.reduced_rectangular K.reduced_subdirect ha hb).mp hab

theorem central_key_bridge [Fintype X] (K : KeyBridgeData P w D free i j)
    (hP : ∀ r, (P.constraint r).Compatible w) (hk : 2 ≤ k)
    (hD : ∀ x, IsCenter (w x) (D x)) :
    IsBridge K.left K.right (endpointBridge (projectRelation P.Solutions free) i j) ∧
      bridgeDiagonal (endpointBridge (projectRelation P.Solutions free) i j) =
        binaryProjection P.Solutions i.val j.val := by
  have hne : ∀ x, (D x).Nonempty := by
    obtain ⟨s, hs, _⟩ := K.left_mem
    exact fun x => ⟨s x, hs.2 x⟩
  apply construct_bridge K hP
  · intro a ha b hb hab
    exact (P.central_projection_fork_iff w hP hk D hD hne free i
      K.reduced_rectangular K.reduced_subdirect ha hb).mp hab
  · intro a ha b hb hab
    exact (P.central_projection_fork_iff w hP hk D hD hne free j
      K.reduced_rectangular K.reduced_subdirect ha hb).mp hab

end KeyBridgeData
end ImpDichotomy.CSP.Heterogeneous
