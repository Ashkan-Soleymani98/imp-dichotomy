import ImpDichotomy.CSP.TrimmedBridges

/-!
# Constructing the prime extension of an actual constraint

A prime certificate for one coordinate fork gives the concrete relation
used at the end of Zhuk Theorem 9.15.  Existentially changing that original
coordinate yields a compatible relation with one new prime cyclic value.
Its zero section is exactly the original rectangular constraint, and its
first projection is a strict extension.  No relation with these desired
properties is supplied as a premise.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {I : Type} {A : I → Type} {k : ℕ} [DecidableEq I]
    {w : ∀ i, (Fin k → A i) → A i}

def primeConstraintExtension (R : Set (∀ j, A j)) (i : I)
    {c : OperationCongruence (w i)} {ω : Set (A i × A i)}
    (C : PrimePairCertificate c ω) : Set ((∀ j, A j) × ZMod C.prime) :=
  {r | ∃ b : A i, Function.update r.1 i b ∈ R ∧ ((r.1 i, b), r.2) ∈ C.relation}

theorem primeConstraintExtension_compatible
    {R : Set (∀ j, A j)} (hR : IsSubuniverse (productOperation w) R) (i : I)
    {c : OperationCongruence (w i)} {ω : Set (A i × A i)}
    (C : PrimePairCertificate c ω) :
    CompatibleRelation (productOperation w) (sumOperation (G := ZMod C.prime) (k := k))
      (primeConstraintExtension R i C) := by
  classical
  intro a z haz
  choose b hb hC using haz
  refine ⟨w i b, ?_, ?_⟩
  · rw [← productOperation_update]
    exact hR _ hb
  · exact C.compatible (fun j => (a j i, b j)) z hC

/-- The first projection is the actual coordinate-extension relation. -/
theorem primeConstraintExtension_projection (R : Set (∀ j, A j)) (i : I)
    {c : OperationCongruence (w i)} {ω : Set (A i × A i)}
    (C : PrimePairCertificate c ω) :
    Prod.fst '' primeConstraintExtension R i C = coordinateExtension R i ω := by
  ext a
  rw [mem_leftProjection_iff]
  constructor
  · rintro ⟨z, b, hb, hC⟩
    refine ⟨b, hb, ?_⟩
    rw [← C.projection]
    exact mem_leftProjection_iff.mpr ⟨z, hC⟩
  · rintro ⟨b, hb, hω⟩
    rw [← C.projection] at hω
    obtain ⟨z, hz⟩ := mem_leftProjection_iff.mp hω
    exact ⟨z, b, hb, hz⟩

/-- A zero in the new coordinate recovers precisely the original relation. -/
theorem primeConstraintExtension_zero_section
    {R : Set (∀ j, A j)} (i : I) (hrect : RectangularAt R i)
    {c : OperationCongruence (w i)} {ω : Set (A i × A i)}
    (hceq : ∀ a b, c.setoid.r a b ↔ (a, b) ∈ coordinateFork R i)
    (hω : congruencePairs c ⊆ ω) (C : PrimePairCertificate c ω) (a : ∀ j, A j) :
    (a, 0) ∈ primeConstraintExtension R i C ↔ a ∈ R := by
  constructor
  · rintro ⟨b, hb, hC⟩
    have hfork : (a i, b) ∈ coordinateFork R i :=
      (hceq _ _).mp ((C.zero_test _ _ 0 hC).mpr rfl)
    have hback := hrect (Function.update a i b) hb (a i) (by
      simpa only [Function.update_self] using coordinateFork_symm hfork)
    simpa only [Function.update_idem, Function.update_eq_self] using hback
  · intro ha
    refine ⟨a i, ?_, ?_⟩
    · simpa only [Function.update_eq_self] using ha
    · exact (C.zero_section _ _).mpr ⟨hω (c.setoid.refl _), c.setoid.refl _⟩

/-- Strict growth is derived from actual subdirectness and a strict pair extension. -/
theorem primeConstraintExtension_projection_strict
    {R : Set (∀ j, A j)} (hsub : IsSubdirectRelation R) (i : I)
    {c : OperationCongruence (w i)} {ω : Set (A i × A i)}
    (hceq : ∀ a b, c.setoid.r a b ↔ (a, b) ∈ coordinateFork R i)
    (hω : congruencePairs c ⊂ ω) (C : PrimePairCertificate c ω) :
    R ⊂ Prod.fst '' primeConstraintExtension R i C := by
  have hpair : coordinateFork R i = congruencePairs c := by
    ext p
    exact (hceq p.1 p.2).symm
  rw [primeConstraintExtension_projection]
  have hsubω : coordinateFork R i ⊆ ω := hpair ▸ hω.le
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨subset_coordinateExtension i hsubω, ?_⟩
  intro heq
  have hfork := coordinateExtension_eq_reflects hsub i hsubω heq
  exact hω.ne (hpair.symm.trans hfork)

/-- The actual local conclusion of Theorem 9.15 from a full-diagonal fork bridge. -/
theorem IsCritical.exists_prime_constraint_extension
    {R : Set (∀ j, A j)} (hR : IsCritical w R) (hsub : IsSubdirectRelation R)
    (i : I) [Finite (A i)] (hrect : RectangularAt R i)
    (hw : IsSpecialWeakNearUnanimity (w i)) (hk : 2 ≤ k)
    {B : Set ((A i × A i) × (A i × A i))}
    (hB : IsBridge (coordinateCongruence w hR.meet_irreducible.closed hsub i hrect)
      (coordinateCongruence w hR.meet_irreducible.closed hsub i hrect) B)
    (hfull : bridgeDiagonal B = Set.univ) :
    ∃ p : ℕ, p.Prime ∧
      IsIdempotent (sumOperation (G := ZMod p) (k := k)) ∧
      ∃ ζ : Set ((∀ j, A j) × ZMod p),
        CompatibleRelation (productOperation w) (sumOperation (G := ZMod p) (k := k)) ζ ∧
        R ⊂ Prod.fst '' ζ ∧ ∀ a, (a, 0) ∈ ζ ↔ a ∈ R := by
  have hc := hR.coordinateCongruence_irreducible hsub i hrect
  obtain ⟨ω, _, _, hstrict, _, ⟨C⟩⟩ :=
    hc.exists_primePairCertificate hw hk hB hfull
  refine ⟨C.prime, C.isPrime, C.idempotent, primeConstraintExtension R i C,
    primeConstraintExtension_compatible hR.meet_irreducible.closed i C,
    primeConstraintExtension_projection_strict hsub i (fun _ _ => Iff.rfl) hstrict C,
    primeConstraintExtension_zero_section i hrect (fun _ _ => Iff.rfl) hstrict.le C⟩

end ImpDichotomy.CSP.Relations
