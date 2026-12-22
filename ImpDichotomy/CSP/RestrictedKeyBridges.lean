import ImpDichotomy.CSP.ProjectionStability
import ImpDichotomy.CSP.ReducedCoordinateForks

/-!
# The relation argument of source 8.23

This factors out the proved finite relation argument common to nonlinear
reductions: a reduced key relation embeds into the ambient relation, and
the already-proved reduction-specific fork reflection identifies the two
ambient endpoint forks.  Both key repairs, the ambient missing tuple,
rectangularity, and the actual endpoint bridge are derived.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I] [∀ i, Finite (A i)]

theorem StableAt.fork_eq_of_restricted_failure
    (w : ∀ i, (Fin k → A i) → A i) {S Q : Set (∀ i, A i)} (D : ∀ i, Set (A i))
    (hS : IsSubuniverse (productOperation w) S) (hsub : IsSubdirectRelation S)
    (i : I) (hrect : RectangularAt Q i)
    {c : OperationCongruence (w i)} (hc : IsIrreducibleCongruence c)
    (hstable : StableAt S i (congruencePairs c))
    (hreflect : ∀ a ∈ D i, ∀ b ∈ D i, (a, b) ∈ coordinateFork S i → (a, b) ∈ coordinateFork Q i)
    (a : ∀ i, D i) (ha : a ∈ typedRestriction Q D) (b : D i)
    (hfail : Function.update a i b ∉ typedRestriction Q D)
    (hcover : ((a i).val, b.val) ∈ chosenStableCover hc) : coordinateFork S i = congruencePairs c := by
  apply hstable.fork_eq_of_excluded_cover hc hS hsub hcover
  intro hfork
  apply hfail
  change domainValues (Function.update a i b) ∈ Q
  rw [domainValues_update]
  exact hrect (domainValues a) ha b.val (hreflect _ (a i).property _ b.property hfork)

set_option maxHeartbeats 800000 in
theorem restricted_key_bridge
    (w : ∀ i, (Fin k → A i) → A i) {S Q : Set (∀ i, A i)} (D : ∀ i, Set (A i))
    (hS : IsSubuniverse (productOperation w) S) (hsub : IsSubdirectRelation S)
    (hQD : ∀ a ∈ Q, ∀ i, a i ∈ D i) (hQS : Q ⊆ S)
    (i j : I) (hij : i ≠ j) (hrect : IsRectangular (typedRestriction Q D))
    (hkey : IsKey (typedRestriction Q D))
    {c : OperationCongruence (w i)} {d : OperationCongruence (w j)}
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d)
    (hstablei : StableAt S i (congruencePairs c)) (hstablej : StableAt S j (congruencePairs d))
    (hreflecti : ∀ a ∈ D i, ∀ b ∈ D i,
      (a, b) ∈ coordinateFork S i → (a, b) ∈ coordinateFork Q i)
    (hreflectj : ∀ a ∈ D j, ∀ b ∈ D j,
      (a, b) ∈ coordinateFork S j → (a, b) ∈ coordinateFork Q j)
    (a b : ∀ i, D i) (ha : a ∈ typedRestriction Q D) (hb : b ∈ typedRestriction Q D)
    (a' : D i) (b' : D j)
    (ha' : Function.update a i a' ∉ typedRestriction Q D)
    (hb' : Function.update b j b' ∉ typedRestriction Q D)
    (hcoveri : ((a i).val, a'.val) ∈ chosenStableCover hc)
    (hcoverj : ((b j).val, b'.val) ∈ chosenStableCover hd) :
    IsBridge c d (endpointBridge S i j) := by
  have hrectQi := (typedRestriction_rectangular_iff D hQD i).mp (hrect i)
  have hrectQj := (typedRestriction_rectangular_iff D hQD j).mp (hrect j)
  have hfki := hstablei.fork_eq_of_restricted_failure w D hS hsub i hrectQi hc
    hreflecti a ha a' ha' hcoveri
  have hfkj := hstablej.fork_eq_of_restricted_failure w D hS hsub j hrectQj hd
    hreflectj b hb b' hb' hcoverj
  have hrectSi := hstablei.rectangular_of_fork_subset hfki.le
  have hrectSj := hstablej.rectangular_of_fork_subset hfkj.le
  obtain ⟨β, hβ, c', d', hc', hd'⟩ := hkey.common_two_repairs i j ha hb ha' hb'
  have hcQ : Function.update (domainValues β) i c'.val ∈ Q := by
    rw [← domainValues_update]
    exact hc'
  have hdQ : Function.update (domainValues β) j d'.val ∈ Q := by
    rw [← domainValues_update]
    exact hd'
  have hnotS : domainValues β ∉ S := by
    intro hβS
    have hfork : (c'.val, (β i).val) ∈ coordinateFork S i := by
      refine ⟨Function.update (domainValues β) i c'.val, hQS hcQ,
        Function.update_self _ _ _, ?_⟩
      rw [Function.update_idem]
      change Function.update (domainValues β) i (domainValues β i) ∈ S
      rwa [Function.update_eq_self]
    have hforkQ := hreflecti _ c'.property _ (β i).property hfork
    have hmem := hrectQi (Function.update (domainValues β) i c'.val) hcQ (β i).val (by
      simpa only [Function.update_self] using hforkQ)
    rw [Function.update_idem] at hmem
    change Function.update (domainValues β) i (domainValues β i) ∈ Q at hmem
    rw [Function.update_eq_self] at hmem
    exact hβ hmem
  have hB := endpointBridge_isBridge hS hsub hij hrectSi hrectSj hnotS (hQS hcQ) (hQS hdQ)
  have hci : coordinateCongruence w hS hsub i hrectSi = c := by
    apply OperationCongruence.ext
    intro u v
    change (u, v) ∈ coordinateFork S i ↔ c.setoid.r u v
    rw [hfki]
    rfl
  have hdj : coordinateCongruence w hS hsub j hrectSj = d := by
    apply OperationCongruence.ext
    intro u v
    change (u, v) ∈ coordinateFork S j ↔ d.setoid.r u v
    rw [hfkj]
    rfl
  rwa [hci, hdj] at hB

end ImpDichotomy.CSP.Relations
