import ImpDichotomy.CSP.IrreducibleForkCongruences
import ImpDichotomy.CSP.NativeDomainRestrictions

/-!
# A binary stable-cover repair has a reduced-domain witness

One-consistency at the other endpoint supplies a row in the reduced
domains.  Its repaired value is in the same original coordinate fork as
any ambient repair witness, so stability transfers the cover pair.  This
justifies the fresh reduced value in Zhuk 9.13's binary leaf argument.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} [DecidableEq I] {R : Set (∀ i, A i)}

theorem coordinateExtension_strict (hsub : IsSubdirectRelation R) (i : I)
    {δ : Set (A i × A i)} (hδ : coordinateFork R i ⊂ δ) :
    R ⊂ coordinateExtension R i δ := by
  apply Set.ssubset_iff_subset_ne.mpr
  exact ⟨subset_coordinateExtension i hδ.le,
    fun heq => hδ.ne (coordinateExtension_eq_reflects hsub i hδ.le heq)⟩

theorem binary_reduced_coordinate_repair {i j : I} (hij : i ≠ j)
    (hcover : ∀ q, q = i ∨ q = j) (domains : ∀ q, Set (A q))
    {δ : Set (A i × A i)} (hstable : StableBinary (coordinateFork R i) δ)
    (a : ∀ q, A q) (ha : a ∈ coordinateExtension R i δ)
    (hother : ∃ b ∈ R, (∀ q, b q ∈ domains q) ∧ b j = a j) :
    ∃ v ∈ domains i, Function.update a i v ∈ R ∧ (a i, v) ∈ δ := by
  obtain ⟨v, hv, hav⟩ := ha
  obtain ⟨b, hb, hdomains, hbj⟩ := hother
  have heq : Function.update a i (b i) = b := by
    funext q
    rcases hcover q with hq | hq
    · subst q
      exact Function.update_self _ _ _
    · subst q
      exact (Function.update_of_ne hij.symm _ _).trans hbj.symm
  have hb' : Function.update a i (b i) ∈ R := heq.symm ▸ hb
  have hvb : (v, b i) ∈ coordinateFork R i := coordinateFork_of_updates a i hv hb'
  exact ⟨b i, hdomains i, hb', hstable.2 (a i) v (b i) hvb hav⟩

end ImpDichotomy.CSP.Relations
