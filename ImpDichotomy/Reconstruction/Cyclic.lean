import ImpDichotomy.Reconstruction.Indicators
import ImpDichotomy.Reconstruction.InvariantSum

/-!
# The integral consequence of a prime-arity cyclic operation

Inputs are indexed by `ZMod p`; cyclicity is written as invariance under every
translation of the input positions. This is the all-rotations form of the usual
cyclic identity. The proof works on the finite basis of each indicator block,
not on the original numerical monomial coordinates.
-/

namespace ImpDichotomy.Reconstruction

set_option maxHeartbeats 1500000

open scoped BigOperators

def tupleShiftAction (p : ℕ) (A : Type) :
    MulAction (Multiplicative (ZMod p)) (ZMod p → A) where
  smul g a := fun i => a (i + g.toAdd)
  one_smul a := by funext i; exact congrArg a (add_zero i)
  mul_smul g h a := by
    funext i
    exact congrArg a (add_assoc i g.toAdd h.toAdd).symm

noncomputable def fixedTuplesEquiv (p : ℕ) (A : Type) :
    letI := tupleShiftAction p A
    MulAction.fixedPoints (Multiplicative (ZMod p)) (ZMod p → A) ≃ A := by
  letI := tupleShiftAction p A
  refine {
    toFun := fun a => a.val 0
    invFun := fun a => ⟨fun _ => a, by intro g; rfl⟩
    left_inv := ?_
    right_inv := fun _ => rfl
  }
  intro a
  apply Subtype.ext
  funext i
  have h := congrFun (a.property (Multiplicative.ofAdd i)) 0
  change a.val (0 + i) = a.val 0 at h
  simpa only [zero_add] using h.symm

def IsTranslationCyclic {p : ℕ} {A : Type} (t : (ZMod p → A) → A) : Prop :=
  ∀ (s : ZMod p) (a : ZMod p → A), t (fun i => a (i + s)) = t a

section Prime

variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A] [DecidableEq A]

def integerDiagonal (t : (ZMod p → A) → A) (z : A → ℤ) : A → ℤ :=
  fun b => ∑ a : ZMod p → A,
    (∏ i : ZMod p, z (a i)) * (if t a = b then 1 else 0)

theorem integerDiagonal_cast (t : (ZMod p → A) → A) (z : A → ℤ) :
    (fun b => (integerDiagonal t z b : ℚ)) =
      operationExtension t (fun _ => fun a => (z a : ℚ)) := by
  classical
  funext b
  simp [integerDiagonal, operationExtension_apply, Finset.sum_apply,
    Pi.single_apply, eq_comm]

/-- The diagonal product reduces to the original integral vector modulo p. -/
theorem integerDiagonal_mod (t : (ZMod p → A) → A)
    (hcyc : IsTranslationCyclic t) (hidem : ∀ a : A, t (fun _ => a) = a)
    (z : A → ℤ) (b : A) :
    (integerDiagonal t z b : ZMod p) = (z b : ZMod p) := by
  classical
  letI := tupleShiftAction p A
  let f : (ZMod p → A) → ZMod p := fun a =>
    (∏ i : ZMod p, (z (a i) : ZMod p)) * (if t a = b then 1 else 0)
  have hgroup : IsPGroup p (Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card])
  have hinv : ∀ (g : Multiplicative (ZMod p)) (a : ZMod p → A),
      f (g • a) = f a := by
    intro g a
    change (∏ i : ZMod p, (z (a (i + g.toAdd)) : ZMod p)) *
      (if t (fun i => a (i + g.toAdd)) = b then 1 else 0) = f a
    rw [hcyc g.toAdd a]
    have hprod : (∏ i : ZMod p, (z (a (i + g.toAdd)) : ZMod p)) =
        ∏ i : ZMod p, (z (a i) : ZMod p) :=
      Fintype.prod_equiv (Equiv.addRight g.toAdd) _ _ (fun _ => rfl)
    rw [hprod]
  have hfixed :
      (∑ a : MulAction.fixedPoints (Multiplicative (ZMod p)) (ZMod p → A), f a.val) =
        ∑ a : A, (z a : ZMod p) ^ p * (if a = b then 1 else 0) := by
    symm
    apply Fintype.sum_equiv (fixedTuplesEquiv p A).symm
    intro a
    simp [fixedTuplesEquiv, f, hidem]
  calc
    (integerDiagonal t z b : ZMod p) = ∑ a : ZMod p → A, f a := by
      simp [integerDiagonal, f]
    _ = ∑ a : MulAction.fixedPoints (Multiplicative (ZMod p)) (ZMod p → A), f a.val :=
      sum_invariant_eq_sum_fixedPoints hgroup f hinv
    _ = (z b : ZMod p) := by
      rw [hfixed]
      simp [ZMod.pow_card]

theorem operationExtension_diagonal_congr (t : (ZMod p → A) → A)
    (hcyc : IsTranslationCyclic t) (hidem : ∀ a : A, t (fun _ => a) = a)
    (z : A → ℤ) :
    ∃ w : A → ℤ,
      operationExtension t (fun _ => fun a => (z a : ℚ)) -
        (fun a => (z a : ℚ)) = (p : ℚ) • (fun a => (w a : ℚ)) := by
  classical
  have hdiv (b : A) : (p : ℤ) ∣ integerDiagonal t z b - z b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, integerDiagonal_mod t hcyc hidem, sub_self]
  choose w hw using hdiv
  refine ⟨w, ?_⟩
  rw [← integerDiagonal_cast]
  funext b
  change (integerDiagonal t z b : ℚ) - (z b : ℚ) = (p : ℚ) * (w b : ℚ)
  exact_mod_cast hw b

end Prime

section Blocks

variable {p : ℕ} [Fact p.Prime] {X D : Type} [Fintype X] [Fintype D]

omit [Fintype X] in
/-- The same congruence holds simultaneously in every indicator block. -/
theorem blockwiseExtension_diagonal_congr
    (d : ℕ) (t : (ZMod p → D) → D) (hcyc : IsTranslationCyclic t)
    (hidem : ∀ a : D, t (fun _ => a) = a)
    (z : (S : SmallSupport X d) → (S.val → D) → ℤ) :
    ∃ w : (S : SmallSupport X d) → (S.val → D) → ℤ,
      blockwiseExtension d t (fun _ => fun S a => (z S a : ℚ)) -
        (fun S a => (z S a : ℚ)) = (p : ℚ) • (fun S a => (w S a : ℚ)) := by
  classical
  have hblock (S : SmallSupport X d) :
      ∃ w : (S.val → D) → ℤ,
        operationExtension (fun a : ZMod p → S.val → D =>
          fun x : S.val => t (fun i => a i x)) (fun _ => fun a => (z S a : ℚ)) -
          (fun a => (z S a : ℚ)) = (p : ℚ) • (fun a => (w a : ℚ)) := by
    apply operationExtension_diagonal_congr
    · intro s a
      funext x
      exact hcyc s (fun i => a i x)
    · intro a
      funext x
      exact hidem (a x)
  choose w hw using hblock
  have hinst : ZMod.decidableEq p = Classical.decEq (ZMod p) := Subsingleton.elim _ _
  rw [hinst] at hw
  refine ⟨w, ?_⟩
  funext S a
  simpa only [blockwiseExtension, MultilinearMap.pi_apply,
    MultilinearMap.compLinearMap_apply, LinearMap.proj_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, operationExtension_apply] using
      congrFun (hw S) a

end Blocks

end ImpDichotomy.Reconstruction
