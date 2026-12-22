import Mathlib

/-!
# Invariant sums for a prime-power group in characteristic p

Apply the standard fixed-point cardinal congruence separately to each fiber of
the invariant weight. Summing those congruences proves the weighted version
needed for the cyclic diagonal calculation.
-/

namespace ImpDichotomy.Reconstruction

open scoped BigOperators

variable {G A : Type} [Group G] [MulAction G A]

noncomputable instance fixedPointsFintype [Fintype A] :
    Fintype (MulAction.fixedPoints G A) := Fintype.ofFinite _

def invariantFiberAction {B : Type} (f : A → B)
    (hinv : ∀ (g : G) (a : A), f (g • a) = f a) (b : B) :
    MulAction G {a : A // f a = b} where
  smul g a := ⟨g • a.val, (hinv g a.val).trans a.property⟩
  one_smul a := Subtype.ext (one_smul G a.val)
  mul_smul g h a := Subtype.ext (mul_smul g h a.val)

noncomputable def fixedFiberEquiv {B : Type} (f : A → B)
    (hinv : ∀ (g : G) (a : A), f (g • a) = f a) (b : B) :
    letI := invariantFiberAction f hinv b
    MulAction.fixedPoints G {a : A // f a = b} ≃
      {a : MulAction.fixedPoints G A // f a.val = b} := by
  letI := invariantFiberAction f hinv b
  refine {
    toFun := fun a => ⟨⟨a.val.val, ?_⟩, a.val.property⟩
    invFun := fun a => ⟨⟨a.val.val, a.property⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro g
    exact congrArg Subtype.val (a.property g)
  · intro g
    apply Subtype.ext
    exact a.val.property g
  · intro a
    rfl
  · intro a
    rfl

/-- An invariant weighted sum for a p-group equals its sum over fixed points
after reducing the weights modulo p. -/
theorem sum_invariant_eq_sum_fixedPoints
    {p : ℕ} [Fact p.Prime] [Fintype A] (hG : IsPGroup p G)
    (f : A → ZMod p) (hinv : ∀ (g : G) (a : A), f (g • a) = f a) :
    (∑ a : A, f a) = ∑ a : MulAction.fixedPoints G A, f a.val := by
  classical
  have hcard (b : ZMod p) :
      (Fintype.card {a : A // f a = b} : ZMod p) =
        (Fintype.card {a : MulAction.fixedPoints G A // f a.val = b} : ZMod p) := by
    letI := invariantFiberAction f hinv b
    have hc := hG.card_modEq_card_fixedPoints {a : A // f a = b}
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hc
    rwa [Fintype.card_congr (fixedFiberEquiv f hinv b)] at hcast
  calc
    (∑ a : A, f a) = ∑ b : ZMod p,
        (Fintype.card {a : A // f a = b} : ZMod p) * b := by
      rw [← Fintype.sum_fiberwise' f (fun b => b)]
      simp
    _ = ∑ b : ZMod p,
        (Fintype.card {a : MulAction.fixedPoints G A // f a.val = b} : ZMod p) * b := by
      simp_rw [hcard]
    _ = ∑ a : MulAction.fixedPoints G A, f a.val := by
      simpa using Fintype.sum_fiberwise'
        (fun a : MulAction.fixedPoints G A => f a.val) (fun b => b)

end ImpDichotomy.Reconstruction
