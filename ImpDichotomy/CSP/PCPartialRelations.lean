import ImpDichotomy.CSP.PCFullFiberAbsorption

/-! # PC binary relation lemmas on the actual right projection

Only the left projection is required to be full. The right carrier is
restricted to the literal image before using subdirect PC theorems.
Universal fibers are then sent back by the actual inclusion homomorphism.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} [Fintype D] {r : ℕ}

def binaryRightProjection (R : Set (D × E)) : Set E := {b | ∃ a, (a,b) ∈ R}

theorem binaryRightProjection_closed
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    {R : Set (D × E)} (hR : CompatibleRelation wD wE R) :
    IsSubuniverse wE (binaryRightProjection R) := by
  classical
  intro b hb
  choose a ha using hb
  exact ⟨wD a,hR a b ha⟩

def relationOnRightProjection (R : Set (D × E)) : Set (D × binaryRightProjection R) :=
  {p | (p.1,p.2.val) ∈ R}

theorem relationOnRightProjection_compatible
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    {R : Set (D × E)} (hR : CompatibleRelation wD wE R) :
    CompatibleRelation wD (restrictedOperation (binaryRightProjection_closed hR))
      (relationOnRightProjection R) := by
  intro a b hab
  exact hR a (fun i => (b i).val) hab

theorem relationOnRightProjection_subdirect {R : Set (D × E)}
    (hleft : ∀ a, ∃ b, (a,b) ∈ R) : IsSubdirect (relationOnRightProjection R) := by
  constructor
  · intro a
    obtain ⟨b,hab⟩ := hleft a
    exact ⟨⟨b,a,hab⟩,hab⟩
  · intro b
    exact b.property

theorem pc_functional_or_full_fiber_of_leftTotal
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hpc : PolynomiallyComplete wD) {R : Set (D × E)}
    (hR : CompatibleRelation wD wE R) (hleft : ∀ a, ∃ b, (a,b) ∈ R) :
    (∀ a a' b, (a,b) ∈ R → (a',b) ∈ R → a = a') ∨
      ∃ b, ∀ a, (a,b) ∈ R := by
  rcases hpc.subdirect_functional_or_full_fiber (relationOnRightProjection_compatible hR)
      (relationOnRightProjection_subdirect hleft) with hfun | hfull
  · left
    intro a a' b hab ha'b
    exact (hfun ⟨b,a,hab⟩).unique hab ha'b
  · obtain ⟨b,hb⟩ := hfull
    exact Or.inr ⟨b.val,hb⟩

theorem pc_full_fibers_binary_absorb_projection
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hw : IsSpecialWeakNearUnanimity wD) (hpc : PolynomiallyComplete wD)
    (hno : NoProperBinaryAbsorber wD) (hnc : NoProperCenter wD)
    {R : Set (D × E)} (hR : CompatibleRelation wD wE R) (hleft : ∀ a, ∃ b, (a,b) ∈ R) :
    BinaryAbsorbs wE (binaryRightProjection R) {b | b ∈ binaryRightProjection R ∧ ∀ a, (a,b) ∈ R} := by
  let hS := binaryRightProjection_closed hR
  let f := restrictedInclusionHom hS
  have habs := pc_full_fibers_binary_absorb hw hpc hno hnc
    (relationOnRightProjection_compatible hR) (relationOnRightProjection_subdirect hleft)
  have h := habs.image f
  have hfull : f '' Set.univ = binaryRightProjection R := by
    ext b
    exact ⟨fun ⟨a,_,ha⟩ => ha ▸ a.property,fun hb => ⟨⟨b,hb⟩,trivial,rfl⟩⟩
  have hC : f '' {b : binaryRightProjection R | ∀ a : D, (a,b) ∈ relationOnRightProjection R} =
      {b | b ∈ binaryRightProjection R ∧ ∀ a, (a,b) ∈ R} := by
    ext b
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · rintro ⟨hb,hba⟩
      exact ⟨⟨b,hb⟩,hba,rfl⟩
  rwa [hfull,hC] at h

end ImpDichotomy.CSP.AlgebraicReductions
