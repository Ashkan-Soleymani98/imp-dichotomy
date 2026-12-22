import ImpDichotomy.CSP.PCDiagonalSurjectivity
import ImpDichotomy.CSP.PCRestrictions

/-! # A literal equality identification preserves PC presentations

Every value of the identified carrier has an actual diagonal preimage.
For every actual PC quotient of the source algebra, the proved ternary
diagonal theorem gives surjectivity after identification. Restriction
therefore preserves the actual PC class presentation. This is the merge
step in the proof of Zhuk Lemma 8.2.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E K : Type} [Fintype D] [Fintype E] [Fintype K] {r : ℕ}

def homEqualizer {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f g : OperationHom wD wE) : Set D := {a | f a = g a}

theorem homEqualizer_closed {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f g : OperationHom wD wE) : IsSubuniverse wD (homEqualizer f g) := by
  intro a ha
  change f (wD a) = g (wD a)
  rw [f.map_operation,g.map_operation]
  exact congrArg wE (funext ha)

theorem pc_quotient_onto_equalizer
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E} {wK : (Fin r → K) → K}
    (f g : OperationHom wD wE) (q : OperationHom wD wK)
    (hq : Function.Surjective q)
    (hwE : IsSpecialWeakNearUnanimity wE) (hwK : IsSpecialWeakNearUnanimity wK)
    (hpc : PolynomiallyComplete wK) (hno : NoProperBinaryAbsorber wK) (hnc : NoProperCenter wK)
    (hdiag : ∀ b : E, ∃ a : D, f a = b ∧ g a = b) :
    Function.Surjective (q.comp (restrictedInclusionHom (homEqualizer_closed f g))) := by
  let R : Set (K × E × E) := {p | ∃ a, q a = p.1 ∧ f a = p.2.1 ∧ g a = p.2.2}
  have hR : CompatibleRelation wK (Algebra.productOperation wE wE) R := by
    intro a b hab
    choose d hq hf hg using hab
    refine ⟨wD d,?_,?_,?_⟩
    · rw [q.map_operation]
      exact congrArg wK (funext hq)
    · rw [f.map_operation]
      exact congrArg wE (funext hf)
    · rw [g.map_operation]
      exact congrArg wE (funext hg)
  have hleft : ∀ a, ∃ tail, (a,tail) ∈ R := by
    intro a
    obtain ⟨d,rfl⟩ := hq a
    exact ⟨(f d,g d),d,rfl,rfl,rfl⟩
  have hRdiag : ∀ b, ∃ a, (a,(b,b)) ∈ R := by
    intro b
    obtain ⟨d,hf,hg⟩ := hdiag b
    exact ⟨q d,d,rfl,hf,hg⟩
  intro a
  obtain ⟨b,d,hdq,hdf,hdg⟩ := pc_diagonal_surjective hwK hwE hpc hno hnc hR hleft hRdiag a
  exact ⟨⟨d,hdf.trans hdg.symm⟩,hdq⟩

omit [Fintype K] in
theorem IsPCSubuniverse.restrict_to_equalizer
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hwD : IsSpecialWeakNearUnanimity wD) (hwE : IsSpecialWeakNearUnanimity wE)
    (f g : OperationHom wD wE)
    (hdiag : ∀ b : E, ∃ a : D, f a = b ∧ g a = b)
    {C : Set D} (hC : IsPCSubuniverse wD C) :
    IsPCSubuniverse (restrictedOperation (homEqualizer_closed f g))
      {a : homEqualizer f g | a.val ∈ C} := by
  apply hC.restrict_of_pc_quotients_surjective hwD (homEqualizer_closed f g)
  intro c hc
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  exact pc_quotient_onto_equalizer f g c.quotientHom c.quotientHom_surjective
    hwE (c.quotientOperation_isSpecialWeakNearUnanimity hwD) hc.1 hc.2.1 hc.2.2 hdiag

end ImpDichotomy.CSP.AlgebraicReductions
