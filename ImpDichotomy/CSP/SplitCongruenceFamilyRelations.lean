import ImpDichotomy.CSP.CongruenceFamilyBodies
import ImpDichotomy.CSP.ParentedGluedDomains
import ImpDichotomy.CSP.NativeSelectedBodySupports
import ImpDichotomy.CSP.SplitVariableSystems

/-! # Actual congruence-family rows with their literal split-parent domains -/

namespace ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily

open Algebra Relations OrbitCover FreeSystemGluing

variable {X : Type} [DecidableEq X] {A : X → Type} {x : X} [Fintype (A x)]
    {k : ℕ} {w : (Fin k → A x) → A x}
    (c d e : OperationCongruence w) {B : Finset (A x)} {U : Set (Fin 2 → B)}
    (K : KeyFamily (CongruenceMerge.problem c d e) (fun _ => B) CongruenceMerge.boundary U)
    (σ : Fin 2≃Fin 2)

def shared : Fin 2 → SplitVariable.Variable x := fun i => .inl (σ i)

noncomputable def bodies (j : K.relations) :
    Parented.Body A (SplitVariable.parent x) (shared (x := x) σ) :=
  CongruenceMerge.familyBody c d e (SplitVariable.parent x) (shared σ) (fun _ => rfl) (K.cover j)

theorem shared_injective : Function.Injective (shared (x := x) σ) := Sum.inl_injective.comp σ.injective

theorem bodyRowRelation_iff (D : ∀ y,Set (A y)) (hDx : D x=(↑B : Set (A x)))
    (j : K.relations) (a : Fin 2 → B) :
    (fun i => (a i).val)∈bodyRowRelation (A := fun z => A (SplitVariable.parent x z)) (shared σ) (fun j => (bodies c d e K σ j).bundle) j
      (fun z => Parented.carrierEquiv (bodies c d e K σ) z ⁻¹'
        D (Parented.parent (bodies c d e K σ) z)) ↔
      a∈(K.cover j).relation (fun _ => B) := by
  constructor
  · rintro ⟨u,hu,hdom,hfree⟩
    have hudom := (Parented.copied_row_domains_iff (bodies c d e K σ) D j u).mp hdom
    have husol : u∈(K.cover j).problem.Solutions := by
      rwa [←(K.cover j).problem.toHeterogeneous_solutions]
    refine ⟨u,husol,?_,?_⟩
    · intro q
      have hq := hudom q
      change u q∈D x at hq
      rwa [hDx] at hq
    · exact hfree
  · rintro ⟨u,hu,hdom,hfree⟩
    refine ⟨u,?_,?_,hfree⟩
    · change u∈(K.cover j).problem.toHeterogeneous.Solutions
      rwa [(K.cover j).problem.toHeterogeneous_solutions]
    · apply (Parented.copied_row_domains_iff (bodies c d e K σ) D j u).mpr
      intro q
      change u q∈D x
      rw [hDx]
      exact hdom q

theorem constant_body_row (D : ∀ y,Set (A y)) (hDx : D x=(↑B : Set (A x)))
    (j : K.relations) (a : B) :
    (fun _ => a.val)∈(bodies c d e K σ j).system.Solutions ∧
      ∀ q,copyEquiv (A := fun z => A (SplitVariable.parent x z)) (shared σ) (fun j => (bodies c d e K σ j).bundle) j q a.val∈
        Parented.carrierEquiv (bodies c d e K σ)
          (copyName (A := fun z => A (SplitVariable.parent x z)) (shared σ) (fun j => (bodies c d e K σ j).bundle) j q) ⁻¹'
            D (Parented.parent (bodies c d e K σ)
              (copyName (A := fun z => A (SplitVariable.parent x z)) (shared σ) (fun j => (bodies c d e K σ j).bundle) j q)) := by
  constructor
  · change (fun _ => a.val)∈(K.cover j).problem.toHeterogeneous.Solutions
    rw [(K.cover j).problem.toHeterogeneous_solutions]
    exact CongruenceMerge.copied_constant_solution c d e (K.cover j) a.val
  · apply (Parented.copied_row_domains_iff (bodies c d e K σ) D j (fun _ => a.val)).mpr
    intro q
    change a.val∈D x
    rw [hDx]
    exact a.property

end ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily
