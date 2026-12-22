import ImpDichotomy.CSP.IrreducibleCongruenceCovers
import ImpDichotomy.Algebra.MinimalAbsorption

/-!
# Compatible bridges between congruences

The four coordinates are stored as two pairs.  Both projection inclusions
are strict, stability retains all four coordinates, and the equivalence of
the two congruence tests is explicit (Zhuk, Section 6.6).
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D E : Type} {k : ℕ}

def bridgeDiagonal (B : Set ((D × D) × (E × E))) : Set (D × E) :=
  {p | ((p.1, p.1), (p.2, p.2)) ∈ B}

structure IsBridge {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (c : OperationCongruence tD) (d : OperationCongruence tE)
    (B : Set ((D × D) × (E × E))) : Prop where
  compatible : CompatibleRelation (Algebra.productOperation tD tD)
    (Algebra.productOperation tE tE) B
  left_stable : ∀ a₁ a₂ a₁' a₂' : D, ∀ b₁ b₂ : E,
    c.setoid.r a₁ a₁' → c.setoid.r a₂ a₂' →
    ((a₁, a₂), (b₁, b₂)) ∈ B → ((a₁', a₂'), (b₁, b₂)) ∈ B
  right_stable : ∀ a₁ a₂ : D, ∀ b₁ b₂ b₁' b₂' : E,
    d.setoid.r b₁ b₁' → d.setoid.r b₂ b₂' →
    ((a₁, a₂), (b₁, b₂)) ∈ B → ((a₁, a₂), (b₁', b₂')) ∈ B
  left_projection : congruencePairs c ⊂ Prod.fst '' B
  right_projection : congruencePairs d ⊂ Prod.snd '' B
  matching : ∀ a₁ a₂ : D, ∀ b₁ b₂ : E, ((a₁, a₂), (b₁, b₂)) ∈ B →
    (c.setoid.r a₁ a₂ ↔ d.setoid.r b₁ b₂)

theorem IsBridge.diagonal_compatible
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {c : OperationCongruence tD} {d : OperationCongruence tE}
    {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    CompatibleRelation tD tE (bridgeDiagonal B) := by
  intro a b hab
  exact hB.compatible (fun i => (a i, a i)) (fun i => (b i, b i)) hab

theorem IsBridge.diagonal_subdirect
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    {c : OperationCongruence tD} {d : OperationCongruence tE}
    {B : Set ((D × D) × (E × E))} (hB : IsBridge c d B) :
    Algebra.IsSubdirect (bridgeDiagonal B) := by
  constructor
  · intro a
    have haa : (a, a) ∈ congruencePairs c := c.setoid.refl a
    obtain ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, hmem, heq⟩ := hB.left_projection.le haa
    have ha₁ : a₁ = a := congrArg Prod.fst heq
    have ha₂ : a₂ = a := congrArg Prod.snd heq
    subst a₁
    subst a₂
    have hbb := (hB.matching a a b₁ b₂ hmem).mp (c.setoid.refl a)
    exact ⟨b₁, hB.right_stable a a b₁ b₂ b₁ b₁ (d.setoid.refl b₁)
      (d.setoid.symm hbb) hmem⟩
  · intro b
    have hbb : (b, b) ∈ congruencePairs d := d.setoid.refl b
    obtain ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, hmem, heq⟩ := hB.right_projection.le hbb
    have hb₁ : b₁ = b := congrArg Prod.fst heq
    have hb₂ : b₂ = b := congrArg Prod.snd heq
    subst b₁
    subst b₂
    have haa := (hB.matching a₁ a₂ b b hmem).mpr (d.setoid.refl b)
    exact ⟨a₁, hB.left_stable a₁ a₂ a₁ a₁ b b (c.setoid.refl a₁)
      (c.setoid.symm haa) hmem⟩

end ImpDichotomy.CSP.Relations
