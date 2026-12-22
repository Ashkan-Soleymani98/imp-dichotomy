import ImpDichotomy.Algebra.Congruences
import ImpDichotomy.Algebra.CyclicLifting

/-!
# Minimal-counterexample reductions for cyclic terms

Claims 4.5 and 4.6 in the proof of Barto--Kozik Theorem 4.2. The hypothesis
on smaller algebras is precisely the strong-induction hypothesis; all quotient,
fiber, and proper-subuniverse reductions are proved here.
-/

namespace ImpDichotomy.CyclicReductions

open Algebra CyclicCriterion CyclicLifting

variable {D : Type} {k p : ℕ}

def SmallerConstantTupleProperty (k p n : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (t : (Fin k → E) → E),
    Fintype.card E < n → IsTaylor t → ConstantTupleProperty (p := p) t

theorem constantTupleProperty_of_subsingleton [Subsingleton D]
    (t : (Fin k → D) → D) : ConstantTupleProperty (p := p) t := by
  intro R hne hshift hclosed
  obtain ⟨a, ha⟩ := hne
  have heq : a = fun _ => a 0 := funext (fun i => Subsingleton.elim _ _)
  exact ⟨a 0, heq ▸ ha⟩

theorem exists_nontrivial_pair_of_not_diagonal
    {t : (Fin k → D) → D} (c : OperationCongruence t)
    (hdiag : ¬ ∀ a b : D, c.setoid.r a b ↔ a = b) :
    ∃ a b : D, a ≠ b ∧ c.setoid.r a b := by
  classical
  by_contra h
  apply hdiag
  intro a b
  constructor
  · intro hab
    by_contra hne
    exact h ⟨a, b, hne, hab⟩
  · intro hab
    subst b
    exact c.setoid.refl a

/-- Claim 4.5: a smallest Taylor algebra failing the constant-tuple property
is simple. Quotient and block cardinal decreases are explicit. -/
theorem isSimple_of_smaller_constantTupleProperty [Fintype D] [NeZero p]
    {t : (Fin k → D) → D} (ht : IsTaylor t)
    (hsmall : SmallerConstantTupleProperty k p (Fintype.card D))
    (hnot : ¬ ConstantTupleProperty (p := p) t) : IsSimple t := by
  classical
  intro c
  by_cases hdiag : ∀ a b : D, c.setoid.r a b ↔ a = b
  · exact Or.inl hdiag
  by_cases hfull : ∀ a b : D, c.setoid.r a b
  · exact Or.inr hfull
  exfalso
  apply hnot
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  have hnontrivial := exists_nontrivial_pair_of_not_diagonal c hdiag
  have hQcard : Fintype.card (Quotient c.setoid) < Fintype.card D := by
    simpa only [Nat.card_eq_fintype_card] using c.quotient_card_lt hnontrivial
  have hQtaylor := c.quotientOperation_isTaylor ht
  have hQconstant := hsmall (Quotient c.setoid) c.quotientOperation hQcard hQtaylor
  have hQidem := c.quotientOperation_idempotent ht.1
  apply constantTupleProperty_of_hom_and_fibers c.quotientHom hQidem hQconstant
  intro q
  let B : Set D := c.quotientHom.fiber q
  have hBclosed : IsSubuniverse t B := c.quotientHom.fiber_isSubuniverse hQidem q
  have hBcard : Fintype.card B < Fintype.card D := by
    simpa only [Nat.card_eq_fintype_card] using c.fiber_card_lt hfull q
  exact hsmall B (restrictedOperation hBclosed) hBcard
    (isTaylor_restrictedOperation hBclosed ht)

/-- Claim 4.6: a cyclic relation without constants over a smallest
counterexample projects onto the whole carrier in every coordinate. -/
theorem coordinateProjections_full_of_smaller_constantTupleProperty [Fintype D]
    {t : (Fin k → D) → D} (ht : IsTaylor t)
    (hsmall : SmallerConstantTupleProperty k p (Fintype.card D))
    (R : Set (ZMod p → D)) (hne : R.Nonempty)
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hnot : ¬ ∃ b : D, (fun _ : ZMod p => b) ∈ R) :
    ∀ i : ZMod p, coordinateProjection R i = Set.univ := by
  classical
  have hproper (B : Set D) (hB : IsSubuniverse t B) (hneB : B.Nonempty)
      (hBproper : B ≠ Set.univ) :
      ConstantTupleProperty (p := p) (restrictedOperation hB) := by
    have hcard := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hBproper)
    have hcardNat : Nat.card B < Nat.card D := by
      simpa only [Nat.card_coe_set_eq, Set.ncard_univ] using hcard
    have hcard' : Fintype.card B < Fintype.card D := by
      simpa only [Nat.card_eq_fintype_card] using hcardNat
    exact hsmall B (restrictedOperation hB) hcard' (isTaylor_restrictedOperation hB ht)
  rcases constant_or_all_coordinateProjections_full hproper R hne hshift hclosed with
    hconstant | hfull
  · exact False.elim (hnot hconstant)
  · exact hfull

end ImpDichotomy.CyclicReductions
