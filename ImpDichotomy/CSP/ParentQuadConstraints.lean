import ImpDichotomy.CSP.ParentPairConstraints
import ImpDichotomy.CSP.RelationBridges

/-! # Actual four-argument constraints between copies of one variable -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X V : Type} {A : X → Type} {k : ℕ}

def parentQuadConstraint (parent : V → X) (x : X) (u₁ u₂ u₃ u₄ : V)
    (h₁ : parent u₁ = x) (h₂ : parent u₂ = x)
    (h₃ : parent u₃ = x) (h₄ : parent u₄ = x)
    (B : Set ((A x × A x) × (A x × A x))) : Constraint V (fun z => A (parent z)) where
  Index := Fin 4
  enumeration := inferInstance
  scope := ![u₁, u₂, u₃, u₄]
  relation := {t | ((castValue h₁ (t 0), castValue h₂ (t 1)),
    (castValue h₃ (t 2), castValue h₄ (t 3))) ∈ B}

theorem parentQuadConstraint_satisfies_iff (parent : V → X) (x : X) (u₁ u₂ u₃ u₄ : V)
    (h₁ : parent u₁ = x) (h₂ : parent u₂ = x)
    (h₃ : parent u₃ = x) (h₄ : parent u₄ = x)
    (B : Set ((A x × A x) × (A x × A x))) (a : ∀ z, A (parent z)) :
    (parentQuadConstraint parent x u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ B).Satisfies a ↔
      ((castValue h₁ (a u₁), castValue h₂ (a u₂)),
        (castValue h₃ (a u₃), castValue h₄ (a u₄))) ∈ B := Iff.rfl

theorem parentQuadConstraint_compatible (parent : V → X) (x : X) (u₁ u₂ u₃ u₄ : V)
    (h₁ : parent u₁ = x) (h₂ : parent u₂ = x)
    (h₃ : parent u₃ = x) (h₄ : parent u₄ = x)
    {B : Set ((A x × A x) × (A x × A x))} (w : ∀ x, (Fin k → A x) → A x)
    (hB : CompatibleRelation (Algebra.productOperation (w x) (w x))
      (Algebra.productOperation (w x) (w x)) B) :
    (parentQuadConstraint parent x u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ B).Compatible
      (fun z => w (parent z)) := by
  intro rows hrows
  change ((castValue h₁ (w (parent u₁) (fun q => rows q (0 : Fin 4))),
    castValue h₂ (w (parent u₂) (fun q => rows q (1 : Fin 4)))),
    (castValue h₃ (w (parent u₃) (fun q => rows q (2 : Fin 4))),
      castValue h₄ (w (parent u₄) (fun q => rows q (3 : Fin 4))))) ∈ B
  rw [castValue_operation w h₁, castValue_operation w h₂,
    castValue_operation w h₃, castValue_operation w h₄]
  exact hB _ _ hrows

theorem parentQuadConstraint_reflexive_branch (parent : V → X) (x : X) (u₁ u₂ u₃ u₄ : V)
    (h₁ : parent u₁ = x) (h₂ : parent u₂ = x)
    (h₃ : parent u₃ = x) (h₄ : parent u₄ = x)
    {B : Set ((A x × A x) × (A x × A x))} (href : ∀ a : A x, ((a, a), (a, a)) ∈ B) :
    (∀ i i' : (parentQuadConstraint parent x u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ B).Index,
      parent ((parentQuadConstraint parent x u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ B).scope i) =
        parent ((parentQuadConstraint parent x u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ B).scope i')) ∧
    ∀ a : ∀ x, A x,
      ((parentQuadConstraint parent x u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ B).pushForward parent).Satisfies a := by
  constructor
  · have hp : ∀ i : Fin 4, parent (![u₁, u₂, u₃, u₄] i) = x := by
      intro i
      fin_cases i
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    exact fun i i' => (hp i).trans (hp i').symm
  · intro a
    change ((castValue h₁ (a (parent u₁)), castValue h₂ (a (parent u₂))),
      (castValue h₃ (a (parent u₃)), castValue h₄ (a (parent u₄)))) ∈ B
    rw [castValue_assignment h₁ a, castValue_assignment h₂ a,
      castValue_assignment h₃ a, castValue_assignment h₄ a]
    exact href (a x)

end ImpDichotomy.CSP.Heterogeneous
