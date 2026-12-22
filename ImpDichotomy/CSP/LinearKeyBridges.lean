import ImpDichotomy.CSP.NativeCoordinateStability
import ImpDichotomy.CSP.ReducedCoordinateForks

/-!
# Source 8.23, linear kernel-class case

The actual tagged relation, its proved fork reflection, the actual least
stable covers, and two key-tuple repairs construct the endpoint bridge.
The diagonal equals the ORIGINAL solution projection: existential tags
add no new original free-coordinate pairs.  Every bridge witness and
missing tuple is constructed in this file.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {k : ℕ} [DecidableEq X]

omit [DecidableEq X] in
theorem binaryProjection_linearTagged_eq (w : ∀ x, (Fin k → A x) → A x)
    (R : Set (∀ x, A x)) (free : Finset X) (i j : free) :
    binaryProjection (linearTaggedProjection w R free) i.val j.val =
      binaryProjection R i.val j.val := by
  ext p
  constructor
  · rintro ⟨t, ⟨a, ha, hfree, _⟩, hti, htj⟩
    exact ⟨a, ha, (hfree i.val i.property).trans hti, (hfree j.val j.property).trans htj⟩
  · rintro ⟨a, ha, hai, haj⟩
    exact ⟨a, subset_linearTaggedProjection w R free ha, hai, haj⟩

variable [∀ x, Finite (A x)]

theorem linearTaggedFork_eq_of_failure
    (w : ∀ x, (Fin k → A x) → A x) (hw : ∀ x, IsWeakNearUnanimity (w x))
    (hk : 2 ≤ k) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (free : Finset X) (base : ∀ x, A x) (i : free)
    (hrect : RectangularAt
      (projectRelation (relationInDomains R (linearClassDomains w base)) free) i)
    (hred : ∀ a ∈ linearClassDomains w base i.val,
      ∃ s ∈ relationInDomains R (linearClassDomains w base), s i.val = a)
    {c : OperationCongruence (w i.val)} (hc : IsIrreducibleCongruence c)
    (hstable : StableAt R i.val (congruencePairs c))
    (a : ∀ i : free, linearClassDomains w base i.val)
    (ha : a ∈ typedRestriction
      (projectRelation (relationInDomains R (linearClassDomains w base)) free)
      (fun i : free => linearClassDomains w base i.val))
    (b : linearClassDomains w base i.val)
    (hfail : Function.update a i b ∉ typedRestriction
      (projectRelation (relationInDomains R (linearClassDomains w base)) free)
      (fun i : free => linearClassDomains w base i.val))
    (hcover : ((a i).val, b.val) ∈ chosenStableCover hc) :
    coordinateFork (linearTaggedProjection w R free) i.val = congruencePairs c := by
  apply (linearTaggedProjection_stableAt w free i.property hstable).fork_eq_of_excluded_cover
    hc (linearTaggedProjection_closed w hR free) (linearTaggedProjection_subdirect w hsub free) hcover
  intro hf
  have hfr := linearTaggedFork_reflect w hw hk hR free base i hrect
    (a i).property b.property (hred _ (a i).property) (hred _ b.property) hf
  apply hfail
  change domainValues (Function.update a i b) ∈
    projectRelation (relationInDomains R (linearClassDomains w base)) free
  rw [domainValues_update]
  exact hrect (domainValues a) ha b.val hfr

set_option maxHeartbeats 800000 in
/-- The source 8.23 bridge in the linear case.  The key relation is on
the actual reduced carrier subtypes, rather than ambient padded domains. -/
theorem linearTagged_key_bridge
    (w : ∀ x, (Fin k → A x) → A x) (hw : ∀ x, IsWeakNearUnanimity (w x))
    (hk : 2 ≤ k) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (free : Finset X) (base : ∀ x, A x) (i j : free) (hij : i ≠ j)
    (hrect : IsRectangular (typedRestriction
      (projectRelation (relationInDomains R (linearClassDomains w base)) free)
      (fun i : free => linearClassDomains w base i.val)))
    (hred : IsSubdirectRelation (typedRestriction
      (projectRelation (relationInDomains R (linearClassDomains w base)) free)
      (fun i : free => linearClassDomains w base i.val)))
    (hkey : IsKey (typedRestriction
      (projectRelation (relationInDomains R (linearClassDomains w base)) free)
      (fun i : free => linearClassDomains w base i.val)))
    {c : OperationCongruence (w i.val)} {d : OperationCongruence (w j.val)}
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d)
    (hstablei : StableAt R i.val (congruencePairs c))
    (hstablej : StableAt R j.val (congruencePairs d))
    (a b : ∀ i : free, linearClassDomains w base i.val)
    (ha : a ∈ typedRestriction
      (projectRelation (relationInDomains R (linearClassDomains w base)) free)
      (fun i : free => linearClassDomains w base i.val))
    (hb : b ∈ typedRestriction
      (projectRelation (relationInDomains R (linearClassDomains w base)) free)
      (fun i : free => linearClassDomains w base i.val))
    (a' : linearClassDomains w base i.val) (b' : linearClassDomains w base j.val)
    (ha' : Function.update a i a' ∉ typedRestriction
      (projectRelation (relationInDomains R (linearClassDomains w base)) free)
      (fun i : free => linearClassDomains w base i.val))
    (hb' : Function.update b j b' ∉ typedRestriction
      (projectRelation (relationInDomains R (linearClassDomains w base)) free)
      (fun i : free => linearClassDomains w base i.val))
    (hcoveri : ((a i).val, a'.val) ∈ chosenStableCover hc)
    (hcoverj : ((b j).val, b'.val) ∈ chosenStableCover hd) :
    IsBridge c d (endpointBridge (linearTaggedProjection w R free) i.val j.val) ∧
      bridgeDiagonal (endpointBridge (linearTaggedProjection w R free) i.val j.val) =
        binaryProjection R i.val j.val := by
  have hRD := projected_in_domains R (linearClassDomains w base) free
  have hrecti := (typedRestriction_rectangular_iff _ hRD i).mp (hrect i)
  have hrectj := (typedRestriction_rectangular_iff _ hRD j).mp (hrect j)
  have hred' := restricted_project_subdirect_witness free hred
  have hfki := linearTaggedFork_eq_of_failure w hw hk hR hsub free base i hrecti
    (hred' i) hc hstablei a ha a' ha' hcoveri
  have hfkj := linearTaggedFork_eq_of_failure w hw hk hR hsub free base j hrectj
    (hred' j) hd hstablej b hb b' hb' hcoverj
  have hstabi := linearTaggedProjection_stableAt w free i.property hstablei
  have hstabj := linearTaggedProjection_stableAt w free j.property hstablej
  have hrectΩi := hstabi.rectangular_of_fork_subset hfki.le
  have hrectΩj := hstabj.rectangular_of_fork_subset hfkj.le
  obtain ⟨β, hβ, c', d', hc', hd'⟩ := hkey.common_two_repairs i j ha hb ha' hb'
  let βΩ := liftClassBoundary w base free β
  have hnotΩ : βΩ ∉ linearTaggedProjection w R free :=
    fun h => hβ ((liftClassBoundary_mem_iff w base free R β).mp h)
  have hcΩ : Function.update βΩ i.val c'.val ∈ linearTaggedProjection w R free := by
    rw [← liftClassBoundary_update]
    exact (liftClassBoundary_mem_iff w base free R _).mpr hc'
  have hdΩ : Function.update βΩ j.val d'.val ∈ linearTaggedProjection w R free := by
    rw [← liftClassBoundary_update]
    exact (liftClassBoundary_mem_iff w base free R _).mpr hd'
  have hclosed := linearTaggedProjection_closed w hR free
  have hSD := linearTaggedProjection_subdirect w hsub free
  have hijval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have hB := endpointBridge_isBridge hclosed hSD hijval hrectΩi hrectΩj hnotΩ hcΩ hdΩ
  have hci : coordinateCongruence w hclosed hSD i.val hrectΩi = c := by
    apply OperationCongruence.ext
    intro u v
    change (u, v) ∈ coordinateFork (linearTaggedProjection w R free) i.val ↔ c.setoid.r u v
    rw [hfki]
    rfl
  have hdj : coordinateCongruence w hclosed hSD j.val hrectΩj = d := by
    apply OperationCongruence.ext
    intro u v
    change (u, v) ∈ coordinateFork (linearTaggedProjection w R free) j.val ↔ d.setoid.r u v
    rw [hfkj]
    rfl
  rw [hci, hdj] at hB
  exact ⟨hB, (endpointBridge_diagonal _ _ _).trans (binaryProjection_linearTagged_eq w R free i j)⟩

end ImpDichotomy.CSP.Relations
