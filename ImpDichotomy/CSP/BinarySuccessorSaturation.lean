import ImpDichotomy.CSP.BinaryCongruenceTransport

/-!
# The actual strict rectangular enlargement in Zhuk 9.13

Saturating a rectangular binary relation by its endpoint congruence
successors produces a strict compatible extension whose endpoint forks
are exactly those successors.  Thus the resulting relation really is a
bijection between their classes.  These are conclusions about the
explicit existential formula, including its witnesses.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E : Type} {k : ℕ}
  {w : (Fin k → D) → D} {v : (Fin k → E) → E}

def binarySaturation (R : Set (D × E))
    (c : OperationCongruence w) (d : OperationCongruence v) : Set (D × E) :=
  {p | ∃ a b, (a, b) ∈ R ∧ c.setoid.r p.1 a ∧ d.setoid.r p.2 b}

theorem binarySaturation_compatible {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (c : OperationCongruence w) (d : OperationCongruence v) :
    CompatibleRelation w v (binarySaturation R c d) := by
  intro a b hab
  choose a' b' ha'b' haa' hbb' using hab
  exact ⟨w a', v b', hR a' b' ha'b', c.compatible a a' haa', d.compatible b b' hbb'⟩

theorem subset_binarySaturation (R : Set (D × E))
    (c : OperationCongruence w) (d : OperationCongruence v) : R ⊆ binarySaturation R c d := by
  rintro ⟨a, b⟩ hab
  exact ⟨a, b, hab, c.setoid.refl a, d.setoid.refl b⟩

theorem binarySaturation_subdirect {R : Set (D × E)} (hsub : IsSubdirect R)
    (c : OperationCongruence w) (d : OperationCongruence v) :
    IsSubdirect (binarySaturation R c d) :=
  ⟨fun a => by
    obtain ⟨b, hab⟩ := hsub.1 a
    exact ⟨b, subset_binarySaturation R c d hab⟩,
    fun b => by
    obtain ⟨a, hab⟩ := hsub.2 b
    exact ⟨a, subset_binarySaturation R c d hab⟩⟩

theorem binarySaturation_flip (R : Set (D × E))
    (c : OperationCongruence w) (d : OperationCongruence v) :
    flipRelation (binarySaturation R c d) = binarySaturation (flipRelation R) d c := by
  ext p
  constructor
  · rintro ⟨a, b, hab, hpa, hpb⟩
    exact ⟨b, a, hab, hpb, hpa⟩
  · rintro ⟨b, a, hab, hpb, hpa⟩
    exact ⟨a, b, hab, hpa, hpb⟩

variable {R : Set (D × E)} {c : OperationCongruence w} {d : OperationCongruence v}

theorem binarySaturation_iff_left (hsub : IsSubdirect R)
    (hmatch : ∀ ⦃a a' b b'⦄, (a, b) ∈ R → (a', b') ∈ R →
      (c.setoid.r a a' ↔ d.setoid.r b b')) (a : D) (b : E) :
    (a, b) ∈ binarySaturation R c d ↔ ∃ u, (u, b) ∈ R ∧ c.setoid.r a u := by
  constructor
  · rintro ⟨u, z, huz, hau, hbz⟩
    obtain ⟨u', hu'b⟩ := hsub.2 b
    have hu'u := (hmatch hu'b huz).mpr hbz
    exact ⟨u', hu'b, c.setoid.trans hau (c.setoid.symm hu'u)⟩
  · rintro ⟨u, hub, hau⟩
    exact ⟨u, b, hub, hau, d.setoid.refl b⟩

theorem binarySaturation_leftFork (hsub : IsSubdirect R)
    (hmatch : ∀ ⦃a a' b b'⦄, (a, b) ∈ R → (a', b') ∈ R →
      (c.setoid.r a a' ↔ d.setoid.r b b')) :
    binaryLeftFork (binarySaturation R c d) = congruencePairs c := by
  ext p
  constructor
  · rintro ⟨b, hab, ha'b⟩
    obtain ⟨u, hub, hau⟩ := (binarySaturation_iff_left hsub hmatch _ _).mp hab
    obtain ⟨u', hu'b, ha'u'⟩ := (binarySaturation_iff_left hsub hmatch _ _).mp ha'b
    exact c.setoid.trans hau (c.setoid.trans ((hmatch hub hu'b).mpr (d.setoid.refl b))
      (c.setoid.symm ha'u'))
  · intro haa'
    obtain ⟨b, hab⟩ := hsub.1 p.1
    exact ⟨b, subset_binarySaturation R c d hab,
      (binarySaturation_iff_left hsub hmatch _ _).mpr ⟨p.1, hab, c.setoid.symm haa'⟩⟩

theorem binarySaturation_rightFork (hsub : IsSubdirect R)
    (hmatch : ∀ ⦃a a' b b'⦄, (a, b) ∈ R → (a', b') ∈ R →
      (c.setoid.r a a' ↔ d.setoid.r b b')) :
    binaryRightFork (binarySaturation R c d) = congruencePairs d := by
  rw [binaryRightFork, binarySaturation_flip]
  exact binarySaturation_leftFork ⟨hsub.2, hsub.1⟩
    (fun {_ _ _ _} h h' => (hmatch h h').symm)

theorem binarySaturation_rectangular (hsub : IsSubdirect R)
    (hmatch : ∀ ⦃a a' b b'⦄, (a, b) ∈ R → (a', b') ∈ R →
      (c.setoid.r a a' ↔ d.setoid.r b b')) : PairRectangular (binarySaturation R c d) := by
  intro a a' b b' hab ha'b ha'b'
  obtain ⟨u, hub, hau⟩ := (binarySaturation_iff_left hsub hmatch _ _).mp hab
  obtain ⟨u', hu'b, ha'u'⟩ := (binarySaturation_iff_left hsub hmatch _ _).mp ha'b
  obtain ⟨z, hzb', ha'z⟩ := (binarySaturation_iff_left hsub hmatch _ _).mp ha'b'
  apply (binarySaturation_iff_left hsub hmatch _ _).mpr
  exact ⟨z, hzb', c.setoid.trans hau
    (c.setoid.trans ((hmatch hub hu'b).mpr (d.setoid.refl b))
      (c.setoid.trans (c.setoid.symm ha'u') ha'z))⟩

theorem binarySaturation_matching (hsub : IsSubdirect R)
    (hmatch : ∀ ⦃a a' b b'⦄, (a, b) ∈ R → (a', b') ∈ R →
      (c.setoid.r a a' ↔ d.setoid.r b b'))
    {a a' : D} {b b' : E}
    (hab : (a, b) ∈ binarySaturation R c d) (ha'b' : (a', b') ∈ binarySaturation R c d) :
    c.setoid.r a a' ↔ d.setoid.r b b' := by
  obtain ⟨u, hub, hau⟩ := (binarySaturation_iff_left hsub hmatch _ _).mp hab
  obtain ⟨u', hu'b', ha'u'⟩ := (binarySaturation_iff_left hsub hmatch _ _).mp ha'b'
  constructor
  · intro haa'
    exact (hmatch hub hu'b').mp
      (c.setoid.trans (c.setoid.symm hau) (c.setoid.trans haa' ha'u'))
  · intro hbb'
    exact c.setoid.trans hau
      (c.setoid.trans ((hmatch hub hu'b').mpr hbb') (c.setoid.symm ha'u'))

theorem binarySaturation_strict (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) (hc : binaryLeftCongruence hR hsub hrect < c) :
    R ⊂ binarySaturation R c d := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨subset_binarySaturation R c d, ?_⟩
  intro heq
  apply (not_le_of_gt hc)
  intro a a' haa'
  obtain ⟨b, hab⟩ := hsub.1 a
  have ha'b : (a', b) ∈ binarySaturation R c d :=
    ⟨a, b, hab, c.setoid.symm haa', d.setoid.refl b⟩
  exact ⟨b, hab, heq.symm ▸ ha'b⟩

def successorSaturation (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) : Set (D × E) :=
  binarySaturation R (congruenceSuccessor (binaryLeftCongruence hR hsub hrect))
    (congruenceSuccessor (binaryRightCongruence hR hsub hrect))

theorem successorSaturation_match [Finite D] [Finite E]
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R) (hrect : PairRectangular R)
    (hc : IsIrreducibleCongruence (binaryLeftCongruence hR hsub hrect))
    (hd : IsIrreducibleCongruence (binaryRightCongruence hR hsub hrect))
    {a a' : D} {b b' : E} (hab : (a, b) ∈ R) (ha'b' : (a', b') ∈ R) :
    (congruenceSuccessor (binaryLeftCongruence hR hsub hrect)).setoid.r a a' ↔
      (congruenceSuccessor (binaryRightCongruence hR hsub hrect)).setoid.r b b' := by
  rw [← transportedCongruence_successor hR hsub hrect hc hd]
  exact (transportedCongruence_rel_iff hR hsub hrect _
    (congruenceSuccessor_strict hc).le hab ha'b').symm

theorem successorSaturation_spec [Finite D] [Finite E]
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R) (hrect : PairRectangular R)
    (hc : IsIrreducibleCongruence (binaryLeftCongruence hR hsub hrect))
    (hd : IsIrreducibleCongruence (binaryRightCongruence hR hsub hrect)) :
    R ⊂ successorSaturation hR hsub hrect ∧
      CompatibleRelation w v (successorSaturation hR hsub hrect) ∧
      IsSubdirect (successorSaturation hR hsub hrect) ∧
      PairRectangular (successorSaturation hR hsub hrect) ∧
      binaryLeftFork (successorSaturation hR hsub hrect) =
        congruencePairs (congruenceSuccessor (binaryLeftCongruence hR hsub hrect)) ∧
      binaryRightFork (successorSaturation hR hsub hrect) =
        congruencePairs (congruenceSuccessor (binaryRightCongruence hR hsub hrect)) := by
  have hmatch : ∀ ⦃a a' b b'⦄, (a, b) ∈ R → (a', b') ∈ R →
      ((congruenceSuccessor (binaryLeftCongruence hR hsub hrect)).setoid.r a a' ↔
        (congruenceSuccessor (binaryRightCongruence hR hsub hrect)).setoid.r b b') :=
    fun {_ _ _ _} hab ha'b' => successorSaturation_match hR hsub hrect hc hd hab ha'b'
  exact ⟨binarySaturation_strict hR hsub hrect (congruenceSuccessor_strict hc),
    binarySaturation_compatible hR _ _, binarySaturation_subdirect hsub _ _,
    binarySaturation_rectangular hsub hmatch, binarySaturation_leftFork hsub hmatch,
    binarySaturation_rightFork hsub hmatch⟩

end ImpDichotomy.CSP.Relations
