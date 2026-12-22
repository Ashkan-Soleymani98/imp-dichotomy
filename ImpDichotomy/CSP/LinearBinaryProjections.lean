import ImpDichotomy.CSP.LinearBinaryRectangles
import ImpDichotomy.CSP.LinearTransport

/-! # Actual linear quotients and projections from a binary relation -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

variable {D E : Type} [Fintype D] [Fintype E] {r : ℕ}
    {w : (Fin r → D) → D} {v : (Fin r → E) → E}

omit [Fintype D] in
theorem binaryLeftCongruence_quotient_isLinear (hr : 2 ≤ r) (hv : IsLinear v)
    {R : Set (D × E)} (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (hrect : PairRectangular R) :
    IsLinear (binaryLeftCongruence hR hsub hrect).quotientOperation := by
  classical
  let c := binaryLeftCongruence hR hsub hrect
  choose lift hlift using hsub.2
  let f : OperationHom v c.quotientOperation := {
    toFun := fun b => c.quotientHom (lift b)
    map_operation := by
      intro args
      change c.quotientHom (lift (v args)) = c.quotientOperation (fun j => c.quotientHom (lift (args j)))
      rw [← c.quotientHom.map_operation]
      apply Quotient.sound
      exact ⟨v args,hlift (v args),hR (fun j => lift (args j)) args (fun j => hlift (args j))⟩
  }
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      obtain ⟨b,hab⟩ := hsub.1 a
      refine ⟨b,?_⟩
      apply Quotient.sound
      exact ⟨b,hlift b,hab⟩
  exact hv.homomorphic_image f hsurj hr

theorem linear_binary_left_projection (hr : 2 ≤ r) (hv : IsLinear v)
    (hno : NoProperBinaryAbsorber w) {R : Set (D × E)}
    (hR : CompatibleRelation w v R) (hsub : IsSubdirect R)
    (B : Set E) (hB : IsSubuniverse v B) :
    IsLinearSubuniverse w {a | ∃ b ∈ B, (a,b) ∈ R} := by
  classical
  have hrect := linear_binary_pairRectangular hr hv hno hR hsub.1
  let c := binaryLeftCongruence hR hsub hrect
  have hc : IsLinear c.quotientOperation := binaryLeftCongruence_quotient_isLinear hr hv hR hsub hrect
  constructor
  · intro args hargs
    choose b hb hab using hargs
    exact ⟨v b,hB b hb,hR args b hab⟩
  · rintro a ⟨b,hb,hab⟩ a' haa'
    obtain ⟨z,haz,ha'z⟩ := linearKernel_le c hc a a' haa'
    exact ⟨b,hb,hrect ha'z haz hab⟩

end ImpDichotomy.CSP.AlgebraicReductions
