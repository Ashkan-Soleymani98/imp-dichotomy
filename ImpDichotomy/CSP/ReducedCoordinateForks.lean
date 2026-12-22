import ImpDichotomy.CSP.RestrictedBoundaryLifts

/-! # Exact coordinate forks on actual reduced carrier subtypes -/

namespace ImpDichotomy.CSP.Relations

variable {I X : Type} {A : X → Type} {B : I → Type}

variable [DecidableEq I]

theorem typedRestriction_fork_iff {R : Set (∀ i, B i)} (D : ∀ i, Set (B i))
    (hRD : ∀ a ∈ R, ∀ i, a i ∈ D i) (i : I) (a b : D i) :
    (a, b) ∈ coordinateFork (typedRestriction R D) i ↔
      (a.val, b.val) ∈ coordinateFork R i := by
  constructor
  · rintro ⟨t, ht, hti, htb⟩
    refine ⟨domainValues t, ht, congrArg Subtype.val hti, ?_⟩
    change domainValues (Function.update t i b) ∈ R at htb
    rwa [domainValues_update] at htb
  · rintro ⟨t, ht, hti, htb⟩
    let tD : ∀ i, D i := fun j => ⟨t j, hRD t ht j⟩
    refine ⟨tD, ht, Subtype.ext hti, ?_⟩
    change domainValues (Function.update tD i b) ∈ R
    rw [domainValues_update]
    exact htb

theorem typedRestriction_rectangular_iff {R : Set (∀ i, B i)} (D : ∀ i, Set (B i))
    (hRD : ∀ a ∈ R, ∀ i, a i ∈ D i) (i : I) :
    RectangularAt (typedRestriction R D) i ↔ RectangularAt R i := by
  constructor
  · intro hrect a ha b hab
    have hbD : b ∈ D i := by
      obtain ⟨t, _, _, htb⟩ := hab
      simpa only [Function.update_self] using hRD (Function.update t i b) htb i
    let aD : ∀ j, D j := fun j => ⟨a j, hRD a ha j⟩
    let bD : D i := ⟨b, hbD⟩
    have hfork : (aD i, bD) ∈ coordinateFork (typedRestriction R D) i :=
      (typedRestriction_fork_iff D hRD i _ _).mpr hab
    have h := hrect aD ha bD hfork
    change domainValues (Function.update aD i bD) ∈ R at h
    rwa [domainValues_update] at h
  · intro hrect a ha b hab
    have hfork := (typedRestriction_fork_iff D hRD i (a i) b).mp hab
    change domainValues (Function.update a i b) ∈ R
    rw [domainValues_update]
    exact hrect (domainValues a) ha b.val hfork

omit [DecidableEq I] in
theorem projected_in_domains (R : Set (∀ x, A x)) (D : ∀ x, Set (A x)) (free : Finset X) :
    ∀ a ∈ projectRelation (relationInDomains R D) free, ∀ i, a i ∈ D i.val := by
  rintro a ⟨t, ht, hta⟩ i
  exact (congrFun hta i) ▸ ht.2 i.val

omit [DecidableEq I] in
theorem restricted_project_subdirect_witness
    {R : Set (∀ x, A x)} {D : ∀ x, Set (A x)} (free : Finset X)
    (hsub : IsSubdirectRelation (typedRestriction
      (projectRelation (relationInDomains R D) free) (fun i : free => D i.val)))
    (i : free) (a : A i.val) (ha : a ∈ D i.val) :
    ∃ t ∈ relationInDomains R D, t i.val = a := by
  obtain ⟨t, ht, hti⟩ := hsub i ⟨a, ha⟩
  obtain ⟨s, hs, hst⟩ := ht
  exact ⟨s, hs, (congrFun hst i).trans (congrArg Subtype.val hti)⟩

end ImpDichotomy.CSP.Relations
