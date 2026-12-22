import ImpDichotomy.CSP.SmallBridgePrimeCertificate
import ImpDichotomy.CSP.MinimalStableExtensions

/-!
# Lifting an actual prime certificate through a full-diagonal bridge

This is the proper-subuniverse induction step of Zhuk Theorem 8.17.  The
smaller algebra and its certificate are concrete data; compatibility and
the original minimal stable extension force the composed relation to have
the whole original projection.  The prime and zero test are retained.
The later solver/theorem induction must supply this smaller certificate;
no global induction principle is a premise of this lemma.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E : Type} {k : ℕ} {w : (Fin k → D) → D} {t : (Fin k → E) → E}

theorem lift_primePairCertificate_through_bridge
    {c : OperationCongruence w} {d : OperationCongruence t}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c c B)
    (hfull : bridgeDiagonal B = Set.univ) (hpair : PairReflexive B)
    (hminimal : IsMinimalStableExtension c (Prod.fst '' B))
    (h : OperationHom t w) (hcong : ∀ a b : E, d.setoid.r a b ↔ c.setoid.r (h a) (h b))
    {ω : Set (E × E)} (hω : congruencePairs d ⊂ ω)
    (hin : ∀ q ∈ ω, (h q.1, h q.2) ∈ Prod.fst '' B)
    (C : PrimePairCertificate d ω) : Nonempty (PrimePairCertificate c (Prod.fst '' B)) := by
  classical
  let ζ : Set ((D × D) × ZMod C.prime) := {r | ∃ q : E × E,
    (r.1, (h q.1, h q.2)) ∈ B ∧ (q, r.2) ∈ C.relation}
  have hζ : CompatibleRelation (Algebra.productOperation w w)
      (sumOperation (G := ZMod C.prime) (k := k)) ζ := by
    intro a b hab
    choose q hqB hqC using hab
    refine ⟨Algebra.productOperation t t q, ?_, C.compatible q b hqC⟩
    have hmem := hB.compatible a (fun r => (h (q r).1, h (q r).2)) hqB
    simpa only [Algebra.productOperation, h.map_operation] using hmem
  let κ : Set (D × D) := Prod.fst '' ζ
  have hκ : CompatibleRelation w w κ := by
    intro a b hab
    choose z hz using fun r => mem_leftProjection_iff.mp (hab r)
    exact mem_leftProjection_iff.mpr ⟨sumOperation z, hζ (fun r => (a r, b r)) z hz⟩
  have hstable : StableBinary (congruencePairs c) κ := by
    constructor
    · intro a b a' haa' hab
      obtain ⟨z, q, hqB, hqC⟩ := mem_leftProjection_iff.mp hab
      exact mem_leftProjection_iff.mpr ⟨z, q,
        hB.left_stable a b a' b (h q.1) (h q.2) haa' (c.setoid.refl b) hqB, hqC⟩
    · intro a b b' hbb' hab
      obtain ⟨z, q, hqB, hqC⟩ := mem_leftProjection_iff.mp hab
      exact mem_leftProjection_iff.mpr ⟨z, q,
        hB.left_stable a b a b' (h q.1) (h q.2) (c.setoid.refl a) hbb' hqB, hqC⟩
  obtain ⟨q, hqω, hqnot⟩ := Set.exists_of_ssubset hω
  have hzero : ((q.1, q.1), 0) ∈ C.relation :=
    (C.zero_section q.1 q.1).mpr ⟨hω.le (d.setoid.refl q.1), d.setoid.refl q.1⟩
  have hdiag (a b : D) : ((a, a), (b, b)) ∈ B :=
    (Eq.to_iff (congrArg (fun R => (a, b) ∈ R) hfull)).mpr (Set.mem_univ _)
  have hσ : congruencePairs c ⊆ κ := by
    rintro ⟨a, b⟩ hab
    refine mem_leftProjection_iff.mpr ⟨0, (q.1, q.1), ?_, hzero⟩
    exact hB.left_stable a a a b (h q.1) (h q.1) (c.setoid.refl a) hab (hdiag a (h q.1))
  have hqκ : (h q.1, h q.2) ∈ κ := by
    have hqImage : q ∈ Prod.fst '' C.relation := C.projection.symm ▸ hqω
    obtain ⟨z, hz⟩ := mem_leftProjection_iff.mp hqImage
    exact mem_leftProjection_iff.mpr ⟨z, q, hpair _ (hin q hqω), hz⟩
  have hqnotc : (h q.1, h q.2) ∉ congruencePairs c :=
    fun hc => hqnot ((hcong q.1 q.2).mpr hc)
  have hstrict : congruencePairs c ⊂ κ :=
    Set.ssubset_iff_subset_ne.mpr ⟨hσ, fun heq => hqnotc
      ((Eq.to_iff (congrArg (fun R => (h q.1, h q.2) ∈ R) heq)).mpr hqκ)⟩
  have hsub : κ ⊆ Prod.fst '' B := by
    intro p hp
    obtain ⟨z, r, hrB, _⟩ := mem_leftProjection_iff.mp hp
    exact mem_leftProjection_iff.mpr ⟨(h r.1, h r.2), hrB⟩
  have hproj : Prod.fst '' ζ = Prod.fst '' B :=
    hminimal.minimal κ hκ hstable hstrict hsub
  refine ⟨⟨C.prime, C.isPrime, ζ, hζ, C.idempotent, hproj, ?_⟩⟩
  intro a b z hz
  obtain ⟨r, hrB, hrC⟩ := hz
  exact (hB.matching a b (h r.1) (h r.2) hrB).trans
    ((hcong r.1 r.2).symm.trans (C.zero_test r.1 r.2 z hrC))

end ImpDichotomy.CSP.Relations
