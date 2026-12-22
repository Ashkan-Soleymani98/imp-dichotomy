import ImpDichotomy.CSP.SplitCongruenceTables

/-!
# Coordinate stability and the actual least stable cover

Stability of a relation in a coordinate transfers to BOTH arguments of
its actual coordinate fork.  Subdirectness places the congruence inside
that fork.  Excluding one actual pair of the least stable cover then
forces equality with the original irreducible congruence, as in 8.23.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I]

def StableAt (R : Set (∀ i, A i)) (i : I) (σ : Set (A i × A i)) : Prop :=
  ∀ a ∈ R, ∀ b, (a i, b) ∈ σ → Function.update a i b ∈ R

theorem StableAt.congruence_subset_fork {w : ∀ i, (Fin k → A i) → A i}
    {R : Set (∀ i, A i)} {i : I} {c : OperationCongruence (w i)}
    (hstable : StableAt R i (congruencePairs c)) (hsub : IsSubdirectRelation R) :
    congruencePairs c ⊆ coordinateFork R i := by
  rintro ⟨a, b⟩ hab
  obtain ⟨t, ht, hti⟩ := hsub i a
  exact ⟨t, ht, hti, hstable t ht b (hti.symm ▸ hab)⟩

theorem StableAt.fork_stable {w : ∀ i, (Fin k → A i) → A i}
    {R : Set (∀ i, A i)} {i : I} {c : OperationCongruence (w i)}
    (hstable : StableAt R i (congruencePairs c)) :
    StableBinary (congruencePairs c) (coordinateFork R i) := by
  constructor
  · intro a b a' haa' hab
    obtain ⟨t, ht, hti, htb⟩ := hab
    refine ⟨Function.update t i a', hstable t ht a' (hti.symm ▸ haa'),
      Function.update_self _ _ _, ?_⟩
    simpa only [Function.update_idem] using htb
  · intro a b b' hbb' hab
    obtain ⟨t, ht, hti, htb⟩ := hab
    refine ⟨t, ht, hti, ?_⟩
    have h := hstable (Function.update t i b) htb b' (by
      simpa only [Function.update_self] using hbb')
    simpa only [Function.update_idem] using h

theorem StableAt.rectangular_of_fork_subset {R : Set (∀ i, A i)} {i : I}
    {σ : Set (A i × A i)} (hstable : StableAt R i σ)
    (hfork : coordinateFork R i ⊆ σ) : RectangularAt R i :=
  fun a ha b hab => hstable a ha b (hfork hab)

theorem StableAt.fork_eq_of_excluded_cover
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)} {i : I} [Finite (A i)]
    {c : OperationCongruence (w i)} (hc : IsIrreducibleCongruence c)
    (hR : IsSubuniverse (productOperation w) R) (hsub : IsSubdirectRelation R)
    (hstable : StableAt R i (congruencePairs c))
    {a b : A i} (hab : (a, b) ∈ chosenStableCover hc)
    (hnot : (a, b) ∉ coordinateFork R i) : coordinateFork R i = congruencePairs c := by
  have hsubfork := hstable.congruence_subset_fork hsub
  by_contra hne
  have hstrict : congruencePairs c ⊂ coordinateFork R i :=
    Set.ssubset_iff_subset_ne.mpr ⟨hsubfork, Ne.symm hne⟩
  exact hnot (chosenStableCover_least hc (coordinateFork_compatible w hR i)
    hstable.fork_stable hstrict hab)

end ImpDichotomy.CSP.Relations
