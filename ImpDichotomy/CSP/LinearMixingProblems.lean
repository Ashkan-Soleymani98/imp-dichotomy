import ImpDichotomy.CSP.MixingWitnessRelation
import ImpDichotomy.CSP.ProjectedStructuralChains
import ImpDichotomy.Algebra.HomSpans

/-!
# Finite data for the induction in Zhuk 8.27

Every field is actual algebra, relation, chain, or witness data from the
source statement. `Concludes` is the required nonempty terminal relation.
The zero-step case and coordinate reversal are checked here; no general
mixing assertion is included as a field or assumed as an external result.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

structure LinearMixingProblem (r s t : ℕ) where
  leftCarrier : Type
  rightCarrier : Type
  leftFinite : Fintype leftCarrier
  rightFinite : Fintype rightCarrier
  leftOperation : (Fin r → leftCarrier) → leftCarrier
  rightOperation : (Fin r → rightCarrier) → rightCarrier
  leftSpecial : IsSpecialWeakNearUnanimity leftOperation
  rightSpecial : IsSpecialWeakNearUnanimity rightOperation
  arity : 2 ≤ r
  relation : Set (leftCarrier × rightCarrier)
  compatible : CompatibleRelation leftOperation rightOperation relation
  subdirect : IsSubdirect relation
  leftChain : StructuralChain leftOperation (s + 1)
  rightChain : StructuralChain rightOperation (t + 1)
  leftLast : leftChain.kinds (Fin.last s) = .linear
  rightLast : rightChain.kinds (Fin.last t) = .linear
  corner : ∃ a ∈ leftChain.stages (Fin.last (s + 1)),
    ∃ b ∈ rightChain.stages (Fin.last (t + 1)), ∃ a' b',
      (a, b') ∈ relation ∧ (a', b) ∈ relation ∧ (a', b') ∈ relation
  prefixWitness : ∃ a ∈ leftChain.stages (Fin.last s).castSucc,
    ∃ b ∈ rightChain.stages (Fin.last t).castSucc, (a, b) ∈ relation

attribute [instance] LinearMixingProblem.leftFinite LinearMixingProblem.rightFinite

namespace LinearMixingProblem

variable {r s t : ℕ}

def Concludes (P : LinearMixingProblem r s t) : Prop :=
  ∃ a ∈ P.leftChain.stages (Fin.last (s + 1)),
    ∃ b ∈ P.rightChain.stages (Fin.last (t + 1)), (a, b) ∈ P.relation

def flip (P : LinearMixingProblem r s t) : LinearMixingProblem r t s where
  leftCarrier := P.rightCarrier
  rightCarrier := P.leftCarrier
  leftFinite := P.rightFinite
  rightFinite := P.leftFinite
  leftOperation := P.rightOperation
  rightOperation := P.leftOperation
  leftSpecial := P.rightSpecial
  rightSpecial := P.leftSpecial
  arity := P.arity
  relation := {p | (p.2, p.1) ∈ P.relation}
  compatible := fun a b hab => P.compatible b a hab
  subdirect := ⟨P.subdirect.2, P.subdirect.1⟩
  leftChain := P.rightChain
  rightChain := P.leftChain
  leftLast := P.rightLast
  rightLast := P.leftLast
  corner := by
    obtain ⟨a, ha, b, hb, a', b', h₁, h₂, h₃⟩ := P.corner
    exact ⟨b, hb, a, ha, b', a', h₂, h₁, h₃⟩
  prefixWitness := by
    obtain ⟨a, ha, b, hb, hab⟩ := P.prefixWitness
    exact ⟨b, hb, a, ha, hab⟩

theorem concludes_flip (P : LinearMixingProblem r s t) : P.flip.Concludes ↔ P.Concludes := by
  constructor
  · rintro ⟨b, hb, a, ha, hab⟩
    exact ⟨a, ha, b, hb, hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨b, hb, a, ha, hab⟩

theorem base (P : LinearMixingProblem r 0 0) : P.Concludes := by
  obtain ⟨a, ha, b, hb, a', b', h₁, h₂, h₃⟩ := P.corner
  have hA : IsLinearSubuniverse P.leftOperation (P.leftChain.stages 1) := by
    have h := P.leftChain.firstType P.leftSpecial P.arity
    have hlast : P.leftChain.kinds 0 = .linear := P.leftLast
    simpa only [hlast, HasStructuralType] using h
  have hB : IsLinearSubuniverse P.rightOperation (P.rightChain.stages 1) := by
    have h := P.rightChain.firstType P.rightSpecial P.arity
    have hlast : P.rightChain.kinds 0 = .linear := P.rightLast
    simpa only [hlast, HasStructuralType] using h
  exact linear_three_corner_intersection P.arity P.compatible hA hB ha hb h₁ h₂ h₃

theorem nonlinear_first_witness (P : LinearMixingProblem r s t)
    (hs : 0 < s) (hfirst : P.leftChain.kinds 0 ≠ .linear) :
    ∃ z ∈ mixingWitnessRelation P.relation,
      z.1.1 ∈ P.leftChain.stages (Fin.last (s + 1)) ∧
      z.1.2 ∈ P.rightChain.stages (Fin.last (t + 1)) ∧ z.2.1 ∈ P.leftChain.stages 1 :=
  mixing_witness_nonlinear_first_step P.leftSpecial P.rightSpecial P.arity P.compatible P.subdirect
    P.leftChain P.rightChain hs hfirst P.leftLast P.rightLast P.corner P.prefixWitness

end LinearMixingProblem

end ImpDichotomy.CSP.AlgebraicReductions
