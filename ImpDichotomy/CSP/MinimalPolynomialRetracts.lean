import ImpDichotomy.CSP.BridgePolynomialMaps

/-!
# Minimal polynomial retracts retaining an off-diagonal pair

Finiteness gives an actual idempotent unary polynomial of minimum image
cardinality among those retaining a specified relation difference.  Its
image need not be a subuniverse of the original operation.  The operation
`h ∘ w` on that image is nevertheless a genuine idempotent WNU whenever
`w` is; this is the retract algebra used in Zhuk Lemma 8.18.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def CarriesDifference (σ δ : Set (D × D)) (h : D → D) : Prop :=
  ∃ a b : D, a ∈ Set.range h ∧ b ∈ Set.range h ∧ (a, b) ∈ δ ∧ (a, b) ∉ σ

theorem exists_minimal_polynomial_retract [Finite D] (w : (Fin k → D) → D)
    (σ δ : Set (D × D)) (hdifference : ∃ p ∈ δ, p ∉ σ) :
    ∃ h : D → D, IsUnaryPolynomial w h ∧ (∀ a, h (h a) = h a) ∧ CarriesDifference σ δ h ∧
      ∀ g : D → D, IsUnaryPolynomial w g → (∀ a, g (g a) = g a) → CarriesDifference σ δ g →
        (Set.range h).ncard ≤ (Set.range g).ncard := by
  classical
  let candidates : Set (D → D) := {h | IsUnaryPolynomial w h ∧
    (∀ a, h (h a) = h a) ∧ CarriesDifference σ δ h}
  have hne : candidates.Nonempty := by
    obtain ⟨⟨a, b⟩, hab, hnot⟩ := hdifference
    exact ⟨id, isUnaryPolynomial_id w, fun _ => rfl,
      a, b, ⟨a, rfl⟩, ⟨b, rfl⟩, hab, hnot⟩
  obtain ⟨h, hh, hmin⟩ := Set.exists_min_image candidates (fun h => (Set.range h).ncard)
    (Set.toFinite _) hne
  exact ⟨h, hh.1, hh.2.1, hh.2.2, fun g hg hid hdiff => hmin g ⟨hg, hid, hdiff⟩⟩

/-- A smaller polynomial retract retaining the difference must have the same image. -/
theorem minimal_polynomial_retract_range_eq [Finite D]
    {σ δ : Set (D × D)} {h g : D → D}
    (hmin : ∀ f : D → D, IsUnaryPolynomial w f → (∀ a, f (f a) = f a) →
      CarriesDifference σ δ f → (Set.range h).ncard ≤ (Set.range f).ncard)
    (hg : IsUnaryPolynomial w g) (hid : (∀ a, g (g a) = g a))
    (hdiff : CarriesDifference σ δ g) (hsub : Set.range g ⊆ Set.range h) :
    Set.range g = Set.range h :=
  Set.eq_of_subset_of_ncard_le hsub (hmin g hg hid hdiff)

theorem fixed_of_mem_range {h : D → D} (hid : (∀ a, h (h a) = h a))
    {a : D} (ha : a ∈ Set.range h) : h a = a := by
  obtain ⟨b, rfl⟩ := ha
  exact hid b

def polynomialRetractOperation (w : (Fin k → D) → D) (h : D → D) :
    (Fin k → Set.range h) → Set.range h :=
  fun a => ⟨h (w (fun j => (a j).val)), ⟨w (fun j => (a j).val), rfl⟩⟩

theorem polynomialRetractOperation_wnu
    {h : D → D} (hid : (∀ a, h (h a) = h a)) (hw : IsWeakNearUnanimity w) :
    IsWeakNearUnanimity (polynomialRetractOperation w h) := by
  constructor
  · intro a
    apply Subtype.ext
    change h (w (fun _ => a.val)) = a.val
    rw [hw.1]
    exact fixed_of_mem_range hid a.property
  · intro a b i j
    apply Subtype.ext
    have hargs (q : Fin k) :
        (fun r => (oneException a b q r).val) = oneException a.val b.val q := by
      funext r
      by_cases hr : r = q <;> simp only [oneException, hr, if_true, if_false]
    change h (w (fun r => (oneException a b i r).val)) =
      h (w (fun r => (oneException a b j r).val))
    rw [hargs, hargs, hw.2 a.val b.val i j]

/-- Original congruences restrict to genuine congruences of the retract operation. -/
def polynomialRetractCongruence {h : D → D} (hpoly : IsUnaryPolynomial w h)
    (c : OperationCongruence w) : OperationCongruence (polynomialRetractOperation w h) where
  setoid := Setoid.comap Subtype.val c.setoid
  compatible := by
    intro a b hab
    exact hpoly.congruence c (c.compatible (fun j => (a j).val) (fun j => (b j).val) hab)

@[simp]
theorem polynomialRetractCongruence_rel {h : D → D} (hpoly : IsUnaryPolynomial w h)
    (c : OperationCongruence w) (a b : Set.range h) :
    (polynomialRetractCongruence hpoly c).setoid.r a b ↔ c.setoid.r a.val b.val := Iff.rfl

end ImpDichotomy.CSP.Relations
