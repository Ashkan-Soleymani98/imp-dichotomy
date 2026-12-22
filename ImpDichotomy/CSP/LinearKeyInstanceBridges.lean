import ImpDichotomy.CSP.LinearKeyBridges
import ImpDichotomy.CSP.MinimalLinearTagForks

/-!
# Source 8.23 for an actual normalized finite linear-reduced instance

The operation and the actual original constraint tables are the inputs.
Stability of every occurrence is transferred to actual solutions, and
minimal linear domains are proved to be actual kernel classes.  The
constructed Omega instance supplies the bridge, with diagonal exactly the
original solution projection.  The assumptions contain neither a bridge
nor fork reflection nor a domain-class presentation.
-/

namespace ImpDichotomy.CSP.Heterogeneous.LinearTags

open Algebra AlgebraicReductions Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
    [Fintype X] [DecidableEq X] [∀ x, Finite (A x)]

def reducedBoundary (P : System X A m) (D : ∀ x, Set (A x)) (free : Finset X) :
    Set (∀ i : free, D i.val) :=
  typedRestriction (projectRelation (relationInDomains P.Solutions D) free) (fun i : free => D i.val)

set_option maxHeartbeats 800000 in
theorem key_bridge
    (P : System X A m) [∀ j, DecidableEq (P.constraint j).Index]
    (w : ∀ x, (Fin k → A x) → A x) (hP : ∀ j, (P.constraint j).Compatible w)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    (hsub : IsSubdirectRelation P.Solutions)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ x, Set (A x))
    (hD : ∀ x, IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse (w x)) (D x))
    (free : Finset X) (i j : free) (hij : i ≠ j)
    (hrect : IsRectangular (reducedBoundary P D free))
    (hred : IsSubdirectRelation (reducedBoundary P D free))
    (hkey : IsKey (reducedBoundary P D free))
    {c : OperationCongruence (w i.val)} {d : OperationCongruence (w j.val)}
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d)
    (hstablei : ∀ r, ∀ ℓ : (P.constraint r).Index, ∀ e : (P.constraint r).scope ℓ = i.val,
      StableAt (P.constraint r).relation ℓ
        {p | (castValue e p.1, castValue e p.2) ∈ congruencePairs c})
    (hstablej : ∀ r, ∀ ℓ : (P.constraint r).Index, ∀ e : (P.constraint r).scope ℓ = j.val,
      StableAt (P.constraint r).relation ℓ
        {p | (castValue e p.1, castValue e p.2) ∈ congruencePairs d})
    (a b : ∀ i : free, D i.val) (ha : a ∈ reducedBoundary P D free)
    (hb : b ∈ reducedBoundary P D free) (a' : D i.val) (b' : D j.val)
    (ha' : Function.update a i a' ∉ reducedBoundary P D free)
    (hb' : Function.update b j b' ∉ reducedBoundary P D free)
    (hcoveri : ((a i).val, a'.val) ∈ chosenStableCover hc)
    (hcoverj : ((b j).val, b'.val) ∈ chosenStableCover hd) :
    IsBridge c d (endpointBridge (boundaryRelation P free w) i.val j.val) ∧
      bridgeDiagonal (endpointBridge (boundaryRelation P free w) i.val j.val) =
        binaryProjection P.Solutions i.val j.val := by
  obtain ⟨base, rfl⟩ := exists_linearClassDomains w hw hk D hD
  rw [boundaryRelation_eq]
  exact linearTagged_key_bridge w hw hk (System.solutions_closed hP) hsub free base i j hij
    hrect hred hkey hc hd
    (P.solutions_stableAt hinj i.val (congruencePairs c) hstablei)
    (P.solutions_stableAt hinj j.val (congruencePairs d) hstablej)
    a b ha hb a' b' ha' hb' hcoveri hcoverj

end ImpDichotomy.CSP.Heterogeneous.LinearTags
