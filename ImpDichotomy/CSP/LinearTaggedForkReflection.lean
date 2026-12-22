import ImpDichotomy.CSP.TaggedForkWitnesses

/-!
# Linear tagged fork reflection (source 8.14)

The four actual WNU combinations reflect a fork of the tagged ambient
projection into the restricted boundary relation.  Only the two selected
endpoint values need restricted solution witnesses; in the source these
come from subdirectness of the reduced boundary relation.  Internal
background values agree modulo the actual linear kernel, as proved by
the tags, and are never assumed equal as elements.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {k : ℕ} [DecidableEq X] [∀ x, Finite (A x)]

omit [DecidableEq X] in
theorem linearClassDomains_isLinear
    (w : ∀ x, (Fin k → A x) → A x) (hw : ∀ x, IsWeakNearUnanimity (w x))
    (hk : 2 ≤ k) (base : ∀ x, A x) (x : X) :
    IsLinearSubuniverse (w x) (linearClassDomains w base x) := by
  letI : Nonempty (A x) := ⟨base x⟩
  exact linear_class_isLinearSubuniverse (hw x).1 (linearKernel (w x))
    (linearKernel_quotient_isLinear hk) (base x)

set_option maxHeartbeats 800000 in
/-- The nontrivial direction of source 8.14, with the exact two local
subdirectness witnesses separated from the rectangularity hypothesis. -/
theorem linearTaggedFork_reflect
    (w : ∀ x, (Fin k → A x) → A x) (hw : ∀ x, IsWeakNearUnanimity (w x))
    (hk : 2 ≤ k) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (productOperation w) R)
    (free : Finset X) (base : ∀ x, A x) (i : free)
    (hrect : RectangularAt
      (projectRelation (relationInDomains R (linearClassDomains w base)) free) i)
    {a b : A i.val}
    (ha : a ∈ linearClassDomains w base i.val) (hb : b ∈ linearClassDomains w base i.val)
    (has : ∃ s ∈ relationInDomains R (linearClassDomains w base), s i.val = a)
    (hbt : ∃ t ∈ relationInDomains R (linearClassDomains w base), t i.val = b)
    (hab : (a, b) ∈ coordinateFork (linearTaggedProjection w R free) i.val) :
    (a, b) ∈ coordinateFork
      (projectRelation (relationInDomains R (linearClassDomains w base)) free) i := by
  obtain ⟨u, hu, v, hv, hui, hvi, hfree, hkernel⟩ :=
    linearTaggedFork_witnesses w free base i ha hb hab
  obtain ⟨s, hs, hsi⟩ := has
  obtain ⟨t, ht, hti⟩ := hbt
  let p : Fin k := ⟨0, by omega⟩
  let q : Fin k := ⟨1, by omega⟩
  have hpq : p ≠ q := by
    intro h
    have h' := congrArg Fin.val h
    change 0 = 1 at h'
    omega
  have simple (v' s' : ∀ x, A x) (hv' : v' ∈ R)
      (hs' : s' ∈ relationInDomains R (linearClassDomains w base)) :
      productOperation w (oneException v' s' p) ∈
        relationInDomains R (linearClassDomains w base) := by
    refine ⟨hR _ (fun j => ?_), fun x => ?_⟩
    · by_cases hj : j = p
      · simpa [oneException, hj] using hs'.1
      · simpa [oneException, hj] using hv'
    · have heq : productOperation w (oneException v' s' p) x =
          pointed (w x) p (v' x) (s' x) := by
        apply congrArg (w x)
        funext j
        by_cases hj : j = p <;> simp [oneException, hj]
      rw [heq]
      exact (linearClassDomains_isLinear w hw hk base x).pointed_mem hk p _ _ (hs'.2 x)
  let rowA := productOperation w (oneException u s p)
  let rowC := productOperation w (oneException v s p)
  let mixed := Function.update (oneException v t p) q u
  let rowC' := productOperation w mixed
  let rowB := productOperation w (oneException v t p)
  have hA : rowA ∈ relationInDomains R (linearClassDomains w base) := simple u s hu hs
  have hC : rowC ∈ relationInDomains R (linearClassDomains w base) := simple v s hv hs
  have hB : rowB ∈ relationInDomains R (linearClassDomains w base) := simple v t hv ht
  have hC' : rowC' ∈ relationInDomains R (linearClassDomains w base) := by
    refine ⟨hR mixed (fun j => ?_), fun x => ?_⟩
    · by_cases hjq : j = q
      · subst j
        simpa only [mixed, Function.update_self] using hu
      · rw [show mixed j = oneException v t p j from Function.update_of_ne hjq _ _]
        by_cases hjp : j = p
        · simpa [oneException, hjp] using ht.1
        · simpa [oneException, hjp] using hv
    · apply (linearClassDomains_isLinear w hw hk base x).operation_mem_of_kernel_background
        hk p (fun j => mixed j x) (v x)
      · simpa [mixed, Function.update_of_ne hpq, oneException] using ht.2 x
      · intro j hjp
        by_cases hjq : j = q
        · subst j
          simpa only [mixed, Function.update_self] using hkernel x
        · simpa only [mixed, Function.update_of_ne hjq, oneException, if_neg hjp]
            using (linearKernel (w x)).setoid.refl (v x)
  have hAi : rowA i.val = a := by
    change w i.val (fun j => oneException u s p j i.val) = a
    have heq : (fun j => oneException u s p j i.val) = fun _ => a := by
      funext j
      by_cases hj : j = p <;> simp [oneException, hj, hui, hsi]
    rw [heq]
    exact (hw i.val).1 a
  have hBi : rowB i.val = b := by
    change w i.val (fun j => oneException v t p j i.val) = b
    have heq : (fun j => oneException v t p j i.val) = fun _ => b := by
      funext j
      by_cases hj : j = p <;> simp [oneException, hj, hvi, hti]
    rw [heq]
    exact (hw i.val).1 b
  have hCC' : rowC i.val = rowC' i.val := by
    change w i.val (fun j => oneException v s p j i.val) = w i.val (fun j => mixed j i.val)
    have hleft : (fun j => oneException v s p j i.val) = oneException b a p := by
      funext j
      by_cases hj : j = p <;> simp [oneException, hj, hvi, hsi]
    have hright : (fun j => mixed j i.val) = oneException b a q := by
      funext j
      by_cases hjq : j = q
      · subst j
        simp [mixed, oneException, hui]
      · by_cases hjp : j = p
        · subst j
          simp [mixed, oneException, hpq, hti]
        · simp [mixed, oneException, hjp, hjq, hvi]
    rw [hleft, hright]
    exact (hw i.val).2 b a p q
  have hAC : ∀ x ∈ free, x ≠ i.val → rowA x = rowC x := by
    intro x hx hxi
    apply congrArg (w x)
    funext j
    by_cases hj : j = p <;> simp [oneException, hj, hfree x hx hxi]
  have hC'B : ∀ x ∈ free, x ≠ i.val → rowC' x = rowB x := by
    intro x hx hxi
    apply congrArg (w x)
    funext j
    by_cases hjq : j = q
    · subst j
      simp [mixed, oneException, Ne.symm hpq, hfree x hx hxi]
    · simp [mixed, Function.update_of_ne hjq]
  have hac := projectedFork_of_tuples free i hA hC hAC
  have hcb := projectedFork_of_tuples free i hC' hB hC'B
  rw [hAi] at hac
  rw [hBi, ← hCC'] at hcb
  exact coordinateFork_trans hrect hac hcb

theorem linearTaggedFork_iff
    (w : ∀ x, (Fin k → A x) → A x) (hw : ∀ x, IsWeakNearUnanimity (w x))
    (hk : 2 ≤ k) {R : Set (∀ x, A x)}
    (hR : IsSubuniverse (productOperation w) R)
    (free : Finset X) (base : ∀ x, A x) (i : free)
    (hrect : RectangularAt
      (projectRelation (relationInDomains R (linearClassDomains w base)) free) i)
    (hsub : ∀ a ∈ linearClassDomains w base i.val,
      ∃ s ∈ relationInDomains R (linearClassDomains w base), s i.val = a)
    {a b : A i.val}
    (ha : a ∈ linearClassDomains w base i.val) (hb : b ∈ linearClassDomains w base i.val) :
    (a, b) ∈ coordinateFork (linearTaggedProjection w R free) i.val ↔
      (a, b) ∈ coordinateFork
        (projectRelation (relationInDomains R (linearClassDomains w base)) free) i := by
  exact ⟨linearTaggedFork_reflect w hw hk hR free base i hrect ha hb (hsub a ha) (hsub b hb),
    linearTaggedFork_of_projectedFork w free base i⟩

end ImpDichotomy.CSP.Relations
