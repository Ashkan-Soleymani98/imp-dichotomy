import ImpDichotomy.CSP.RectangularForks

/-!
# Irreducibility of coordinate-fork congruences

This proves Zhuk Lemma 8.11 with the paper's stronger meaning of an
irreducible congruence: meet irreducibility among compatible binary
relations stable under the congruence in both arguments.  These competing
relations need not themselves be equivalence relations.  The proof lifts
them to genuine compatible extensions of the original critical relation.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ}

def congruencePairs {t : (Fin k → D) → D} (c : OperationCongruence t) : Set (D × D) :=
  {p | c.setoid.r p.1 p.2}

def StableBinary (σ δ : Set (D × D)) : Prop :=
  (∀ a b a' : D, (a, a') ∈ σ → (a, b) ∈ δ → (a', b) ∈ δ) ∧
  (∀ a b b' : D, (b, b') ∈ σ → (a, b) ∈ δ → (a, b') ∈ δ)

structure IsIrreducibleCongruence {t : (Fin k → D) → D}
    (c : OperationCongruence t) : Prop where
  proper : congruencePairs c ≠ Set.univ
  irreducible : ∀ δ ε : Set (D × D),
    CompatibleRelation t t δ → CompatibleRelation t t ε →
    StableBinary (congruencePairs c) δ → StableBinary (congruencePairs c) ε →
    congruencePairs c = δ ∩ ε → congruencePairs c = δ ∨ congruencePairs c = ε

variable {I : Type} {A : I → Type} [DecidableEq I]

def coordinateExtension (R : Set (∀ i, A i)) (i : I) (δ : Set (A i × A i)) :
    Set (∀ i, A i) :=
  {a | ∃ b : A i, Function.update a i b ∈ R ∧ (a i, b) ∈ δ}

theorem coordinateExtension_closed (w : ∀ i, (Fin k → A i) → A i)
    {R : Set (∀ i, A i)} (hR : IsSubuniverse (productOperation w) R)
    (i : I) {δ : Set (A i × A i)} (hδ : CompatibleRelation (w i) (w i) δ) :
    IsSubuniverse (productOperation w) (coordinateExtension R i δ) := by
  classical
  intro a ha
  choose b hb hδb using ha
  refine ⟨w i b, ?_, hδ (fun j => a j i) b hδb⟩
  rw [← productOperation_update]
  exact hR _ hb

theorem subset_coordinateExtension {R : Set (∀ i, A i)} (i : I)
    {δ : Set (A i × A i)} (hδ : coordinateFork R i ⊆ δ) :
    R ⊆ coordinateExtension R i δ := by
  intro a ha
  have hupdate : Function.update a i (a i) ∈ R := by rw [Function.update_eq_self]; exact ha
  exact ⟨a i, hupdate, hδ ⟨a, ha, rfl, hupdate⟩⟩

theorem coordinateFork_of_updates {R : Set (∀ i, A i)} (a : ∀ i, A i) (i : I)
    {b c : A i} (hb : Function.update a i b ∈ R) (hc : Function.update a i c ∈ R) :
    (b, c) ∈ coordinateFork R i := by
  refine ⟨Function.update a i b, hb, Function.update_self _ _ _, ?_⟩
  simpa only [Function.update_idem] using hc

/-- The lifting construction reflects equality with the base relation;
global subdirectness supplies the witness for an arbitrary binary pair. -/
theorem coordinateExtension_eq_reflects {R : Set (∀ i, A i)}
    (hsub : IsSubdirectRelation R) (i : I) {δ : Set (A i × A i)}
    (hδ : coordinateFork R i ⊆ δ) (heq : R = coordinateExtension R i δ) :
    coordinateFork R i = δ := by
  apply Set.Subset.antisymm hδ
  rintro ⟨a, b⟩ hab
  obtain ⟨c, hc, hci⟩ := hsub i b
  have hupdate : Function.update (Function.update c i a) i b = c := by
    rw [Function.update_idem, ← hci, Function.update_eq_self]
  have hext : Function.update c i a ∈ coordinateExtension R i δ :=
    ⟨b, hupdate.symm ▸ hc, by simpa only [Function.update_self] using hab⟩
  have hmem : Function.update c i a ∈ R :=
    (Eq.to_iff (congrArg (fun T => Function.update c i a ∈ T) heq)).mpr hext
  exact ⟨Function.update c i a, hmem, Function.update_self _ _ _, hupdate.symm ▸ hc⟩

/-- Stability lets the two existential coordinate witnesses be replaced by
the same witness.  Consequently the extension construction preserves an
intersection equal to the original coordinate fork. -/
theorem coordinateExtension_inter {R : Set (∀ i, A i)} (i : I)
    (hrect : RectangularAt R i) {δ ε : Set (A i × A i)}
    (hε : StableBinary (coordinateFork R i) ε)
    (heq : coordinateFork R i = δ ∩ ε) :
    R = coordinateExtension R i δ ∩ coordinateExtension R i ε := by
  have hδ : coordinateFork R i ⊆ δ := heq ▸ Set.inter_subset_left
  have hεsub : coordinateFork R i ⊆ ε := heq ▸ Set.inter_subset_right
  apply Set.Subset.antisymm
  · exact fun a ha => ⟨subset_coordinateExtension i hδ ha, subset_coordinateExtension i hεsub ha⟩
  · rintro a ⟨⟨b, hb, hδb⟩, ⟨c, hc, hεc⟩⟩
    have hcb : (c, b) ∈ coordinateFork R i := coordinateFork_of_updates a i hc hb
    have hεb := hε.2 (a i) c b hcb hεc
    have hab : (a i, b) ∈ coordinateFork R i :=
      (Eq.to_iff (congrArg (fun T => (a i, b) ∈ T) heq)).mpr ⟨hδb, hεb⟩
    have hback := hrect (Function.update a i b) hb (a i) (by
      simpa only [Function.update_self] using coordinateFork_symm hab)
    rw [Function.update_idem, Function.update_eq_self] at hback
    exact hback

/-- Lemma 8.11, with compatible stable binary relations as the competing
factors.  No maximal-congruence or CSP solver premise is used. -/
theorem IsCritical.coordinateCongruence_irreducible
    {w : ∀ i, (Fin k → A i) → A i} {R : Set (∀ i, A i)}
    (hR : IsCritical w R) (hsub : IsSubdirectRelation R) (i : I)
    (hrect : RectangularAt R i) :
    IsIrreducibleCongruence (coordinateCongruence w hR.meet_irreducible.closed hsub i hrect) := by
  refine ⟨coordinateFork_proper hR.no_dummy i hrect, ?_⟩
  intro δ ε hδ hε _hstableδ hstableε heq
  change coordinateFork R i = δ ∩ ε at heq
  have hδsub : coordinateFork R i ⊆ δ := heq ▸ Set.inter_subset_left
  have hεsub : coordinateFork R i ⊆ ε := heq ▸ Set.inter_subset_right
  have hinter := coordinateExtension_inter i hrect hstableε heq
  rcases hR.meet_irreducible.irreducible _ _
    (coordinateExtension_closed w hR.meet_irreducible.closed i hδ)
    (coordinateExtension_closed w hR.meet_irreducible.closed i hε) hinter with h | h
  · exact Or.inl (coordinateExtension_eq_reflects hsub i hδsub h)
  · exact Or.inr (coordinateExtension_eq_reflects hsub i hεsub h)

end ImpDichotomy.CSP.Relations
