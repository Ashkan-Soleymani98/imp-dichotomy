import ImpDichotomy.CSP.EpsilonRelations
import ImpDichotomy.CSP.RetractPolynomialTerms

/-!
# Exact epsilon semantics on the polynomial retract

Every existential witness in the four-copy pp formula is mapped through
an actual unary polynomial.  Idempotence fixes the four displayed retract
values.  Thus epsilon built from the retracted bridge is exactly the
restriction of the actual original epsilon relation, including witnesses.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D} {h : D → D}

theorem IsUnaryPolynomial.epsilon_mem (hpoly : IsUnaryPolynomial w h)
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    {a₁ a₂ b₁ b₂ : D} (hab : ((a₁, a₂), (b₁, b₂)) ∈ epsilonRelation B) :
    ((h a₁, h a₂), (h b₁, h b₂)) ∈ epsilonRelation B := by
  obtain ⟨z, z', ⟨x, y, y', h₁, h₂⟩, ⟨u, v, v', h₃, h₄⟩⟩ := hab
  exact ⟨h z, h z', ⟨h x, h y, h y', hpoly.bridge_mem hB href h₁, hpoly.bridge_mem hB href h₂⟩,
    ⟨h u, h v, h v', hpoly.bridge_mem hB href h₃, hpoly.bridge_mem hB href h₄⟩⟩

private theorem map_transfer_to_retract
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (z z' : D) (a b : Set.range h)
    (ht : ((z, z'), (a.val, b.val)) ∈ epsilonTransfer B) :
    ((retractLift h z, retractLift h z'), (a, b)) ∈ epsilonTransfer (retractBridge B h) := by
  obtain ⟨x, y, y', h₁, h₂⟩ := ht
  refine ⟨retractLift h x, retractLift h y, retractLift h y', ?_, ?_⟩
  · have hm := hpoly.bridge_mem hB href h₁
    rwa [fixed_of_mem_range hid a.property] at hm
  · have hm := hpoly.bridge_mem hB href h₂
    rwa [fixed_of_mem_range hid b.property] at hm

theorem epsilonRelation_retract_iff
    {c d : OperationCongruence w} {B : Set ((D × D) × (D × D))}
    (hB : IsBridge c d B) (href : BridgeReflexive B)
    (hpoly : IsUnaryPolynomial w h) (hid : ∀ a, h (h a) = h a)
    (a₁ a₂ b₁ b₂ : Set.range h) :
    ((a₁, a₂), (b₁, b₂)) ∈ epsilonRelation (retractBridge B h) ↔
      ((a₁.val, a₂.val), (b₁.val, b₂.val)) ∈ epsilonRelation B := by
  constructor
  · rintro ⟨z, z', ⟨x, y, y', h₁, h₂⟩, ⟨u, v, v', h₃, h₄⟩⟩
    exact ⟨z.val, z'.val, ⟨x.val, y.val, y'.val, h₁, h₂⟩,
      ⟨u.val, v.val, v'.val, h₃, h₄⟩⟩
  · rintro ⟨z, z', hp, hq⟩
    exact ⟨retractLift h z, retractLift h z',
      map_transfer_to_retract hB href hpoly hid z z' a₁ a₂ hp,
      map_transfer_to_retract hB href hpoly hid z z' b₁ b₂ hq⟩

end ImpDichotomy.CSP.Relations
