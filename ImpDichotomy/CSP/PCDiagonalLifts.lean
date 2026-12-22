import ImpDichotomy.CSP.PCTernaryDiagonal
import ImpDichotomy.CSP.PCPartialRelations
import ImpDichotomy.CSP.AbsorbingDiagonal

/-! # The two actual diagonal reductions used in Zhuk Lemma 7.19 -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D E : Type} [Fintype D] [Fintype E] {r : ℕ}

theorem pc_pair_full_fiber_diagonal [Nonempty D]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hwD : IsSpecialWeakNearUnanimity wD) (hwE : IsIdempotent wE)
    (hpc : PolynomiallyComplete wD) (hno : NoProperBinaryAbsorber wD) (hnc : NoProperCenter wD)
    {R : Set (D × E × E)} (hR : CompatibleRelation wD (Algebra.productOperation wE wE) R)
    (hleft : ∀ a, ∃ tail, (a,tail) ∈ R) (hdiag : ∀ b, ∃ a, (a,(b,b)) ∈ R)
    (hfull : ∃ tail, ∀ a, (a,tail) ∈ R) :
    ∃ b, ∀ a, (a,(b,b)) ∈ R := by
  classical
  have habs := pc_full_fibers_binary_absorb_projection hwD hpc hno hnc hR hleft
  obtain ⟨tail,htail⟩ := hfull
  have hne : ({tail | tail ∈ binaryRightProjection R ∧ ∀ a, (a,tail) ∈ R} : Set (E × E)).Nonempty :=
    ⟨tail,⟨Classical.arbitrary D,htail _⟩,htail⟩
  have hrefl : ∀ b, (b,b) ∈ binaryRightProjection R := hdiag
  obtain ⟨b,hb⟩ := habs.exists_diagonal hwE hne hrefl
  exact ⟨b,hb.2⟩

def quotientTernaryImage {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f : OperationHom wE wD) (R : Set (D × E × E)) : Set (Fin 3 → D) :=
  {row | ∃ a b c, (a,(b,c)) ∈ R ∧ row 0 = a ∧ row 1 = f b ∧ row 2 = f c}

theorem quotientTernaryImage_closed
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f : OperationHom wE wD) {R : Set (D × E × E)}
    (hR : CompatibleRelation wD (Algebra.productOperation wE wE) R) :
    IsSubuniverse (powerOperation wD) (quotientTernaryImage f R) := by
  classical
  intro rows hrows
  choose a b c hRabc h0 h1 h2 using hrows
  refine ⟨wD a,wE b,wE c,hR a (fun i => (b i,c i)) hRabc,?_,?_,?_⟩
  · exact congrArg wD (funext h0)
  · rw [f.map_operation]
    exact congrArg wD (funext h1)
  · rw [f.map_operation]
    exact congrArg wD (funext h2)

theorem pc_quotient_diagonal_lift
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hw : IsSpecialWeakNearUnanimity wD) (hpc : PolynomiallyComplete wD)
    (hno : NoProperBinaryAbsorber wD) (hnc : NoProperCenter wD)
    (f : OperationHom wE wD) (hf : Function.Surjective f)
    {R : Set (D × E × E)} (hR : CompatibleRelation wD (Algebra.productOperation wE wE) R)
    (hleft : ∀ a, ∃ tail, (a,tail) ∈ R) (hdiag : ∀ b, ∃ a, (a,(b,b)) ∈ R) :
    ∀ a, ∃ b c, (a,(b,c)) ∈ R ∧ f b = f c := by
  classical
  have hsub : IsSubdirectRelation (quotientTernaryImage f R) := by
    intro i a
    fin_cases i
    · obtain ⟨⟨b,c⟩,habc⟩ := hleft a
      exact ⟨![a,f b,f c],⟨a,b,c,habc,rfl,rfl,rfl⟩,rfl⟩
    · obtain ⟨b,rfl⟩ := hf a
      obtain ⟨d,hdb⟩ := hdiag b
      exact ⟨![d,f b,f b],⟨d,b,b,hdb,rfl,rfl,rfl⟩,rfl⟩
    · obtain ⟨b,rfl⟩ := hf a
      obtain ⟨d,hdb⟩ := hdiag b
      exact ⟨![d,f b,f b],⟨d,b,b,hdb,rfl,rfl,rfl⟩,rfl⟩
  have hqdiag : ∀ b : D, ∃ a, ![a,b,b] ∈ quotientTernaryImage f R := by
    intro b
    obtain ⟨c,rfl⟩ := hf b
    obtain ⟨a,hac⟩ := hdiag c
    exact ⟨a,a,c,c,hac,rfl,rfl,rfl⟩
  intro a
  obtain ⟨q,d,b,c,hdR,hda,hqb,hqc⟩ := pc_ternary_diagonal_surjective hw hpc hno hnc
    (quotientTernaryImage_closed f hR) hsub hqdiag a
  have hda' : a = d := hda
  exact ⟨b,c,hda'.symm ▸ hdR,hqb.symm.trans hqc⟩

end ImpDichotomy.CSP.AlgebraicReductions
