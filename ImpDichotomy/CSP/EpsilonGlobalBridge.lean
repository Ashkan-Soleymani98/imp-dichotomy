import ImpDichotomy.CSP.EpsilonMatching
import ImpDichotomy.CSP.EpsilonRetractLifting

/-!
# Lifting epsilon matching from the minimum retract to the original domain

An actual matching failure defines a strict compatible stable defect
relation.  The least original right projection must be contained in it.
A retained noncongruence pair then maps into the actual retract epsilon,
contradicting its proved matching.  Thus the original epsilon relation
is a genuine self-bridge, not merely its retract restriction.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D} {h : D → D}

def epsilonDefect (B : Set ((D × D) × (D × D))) : Set (D × D) :=
  {p | ∃ x : D, ((x, x), p) ∈ epsilonRelation B}

theorem epsilonDefect_compatible {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) :
    CompatibleRelation w w (epsilonDefect B) := by
  classical
  intro a b hab
  choose x hx using hab
  exact ⟨w x, epsilonRelation_compatible hB (fun j => (x j, x j))
    (fun j => (a j, b j)) hx⟩

theorem epsilonDefect_stable {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) :
    StableBinary (congruencePairs d) (epsilonDefect B) := by
  constructor
  · rintro a b a' haa' ⟨x, hx⟩
    exact ⟨x, epsilonRelation_right_stable hB _ _ _ _ _ _ haa' (d.setoid.refl b) hx⟩
  · rintro a b b' hbb' ⟨x, hx⟩
    exact ⟨x, epsilonRelation_right_stable hB _ _ _ _ _ _ (d.setoid.refl a) hbb' hx⟩

theorem epsilonRelation_matching_of_retract
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hleast : ∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs d) δ →
      congruencePairs d ⊂ δ → Prod.snd '' B ⊆ δ)
    (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (hdifference : CarriesDifference (congruencePairs d) (Prod.snd '' B) h)
    (hret : ∀ a₁ a₂ b₁ b₂ : Set.range h,
      ((a₁, a₂), (b₁, b₂)) ∈ epsilonRelation (retractBridge B h) →
      (d.setoid.r a₁.val a₂.val ↔ d.setoid.r b₁.val b₂.val))
    (a₁ a₂ b₁ b₂ : D) (hab : ((a₁, a₂), (b₁, b₂)) ∈ epsilonRelation B) :
    d.setoid.r a₁ a₂ ↔ d.setoid.r b₁ b₂ := by
  have forward (x₁ x₂ y₁ y₂ : D) (hxy : ((x₁, x₂), (y₁, y₂)) ∈ epsilonRelation B)
      (hx : d.setoid.r x₁ x₂) : d.setoid.r y₁ y₂ := by
    by_contra hy
    have hstrict : congruencePairs d ⊂ epsilonDefect B := by
      apply Set.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b⟩ hd
        exact ⟨a, epsilonRelation_right_stable hB _ _ _ _ _ _ (d.setoid.refl a) hd
          (epsilonRelation_reflexive href a)⟩
      · intro heq
        have hm : (y₁, y₂) ∈ epsilonDefect B := ⟨x₁,
          epsilonRelation_left_stable hB _ _ _ _ _ _ (d.setoid.refl x₁) (d.setoid.symm hx) hxy⟩
        exact hy ((Eq.to_iff (congrArg (fun R => (y₁, y₂) ∈ R) heq)).mpr hm)
    obtain ⟨u, v, hu, hv, huv, hnot⟩ := hdifference
    obtain ⟨z, hz⟩ := hleast _ (epsilonDefect_compatible hB) (epsilonDefect_stable hB) hstrict huv
    have hzh := hpoly.epsilon_mem hB href hz
    rw [fixed_of_mem_range hid hu, fixed_of_mem_range hid hv] at hzh
    let u' : Set.range h := ⟨u, hu⟩
    let v' : Set.range h := ⟨v, hv⟩
    have hrestr : ((retractLift h z, retractLift h z), (u', v')) ∈
        epsilonRelation (retractBridge B h) :=
      (epsilonRelation_retract_iff hB href hpoly hid _ _ _ _).mpr hzh
    exact hnot ((hret _ _ _ _ hrestr).mp (d.setoid.refl _))
  exact ⟨forward _ _ _ _ hab,
    forward _ _ _ _ (epsilonRelation_symm B hab)⟩

theorem epsilonRelation_isBridge_of_retract
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hcross : ∀ a₁ a₂ b₁ b₂ : D, ((a₁, a₂), (b₁, b₂)) ∈ B → d.setoid.r a₁ b₂)
    (hleft : Prod.fst '' B ⊆ congruencePairs d)
    (hleast : ∀ δ : Set (D × D), CompatibleRelation w w δ → StableBinary (congruencePairs d) δ →
      congruencePairs d ⊂ δ → Prod.snd '' B ⊆ δ)
    (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (hdifference : CarriesDifference (congruencePairs d) (Prod.snd '' B) h)
    (hret : ∀ a₁ a₂ b₁ b₂ : Set.range h,
      ((a₁, a₂), (b₁, b₂)) ∈ epsilonRelation (retractBridge B h) →
      (d.setoid.r a₁.val a₂.val ↔ d.setoid.r b₁.val b₂.val)) :
    IsBridge d d (epsilonRelation B) :=
  epsilonRelation_isBridge_of_matching hB href hcross hleft
    (epsilonRelation_matching_of_retract hB href hleast hpoly hid hdifference hret)

end ImpDichotomy.CSP.Relations
