import ImpDichotomy.CSP.SplitCongruenceFamilyRelations
import ImpDichotomy.CSP.NativeFreeSystemAssembly
import ImpDichotomy.CSP.ParentedGluedReadbacks

/-! # Retaining actual split-background witnesses and every other copied cover -/

namespace ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily

open Algebra Relations OrbitCover FreeSystemGluing

variable {X : Type} [DecidableEq X] [Fintype X] {A : X → Type} {x : X} [Fintype (A x)]
    {k : ℕ} {w : (Fin k → A x) → A x}
    (c d e : OperationCongruence w) {B : Finset (A x)} {U : Set (Fin 2 → B)}
    (K : KeyFamily (CongruenceMerge.problem c d e) (fun _ => B) CongruenceMerge.boundary U)
    (σ : Fin 2≃Fin 2)

noncomputable def rowDomains (D : ∀ y,Set (A y)) :
    ∀ z : Parented.Variables (bodies c d e K σ),
      Set (Carrier (A := fun z => A (SplitVariable.parent x z)) (shared σ)
        (fun j => (bodies c d e K σ j).bundle) z) :=
  fun z => Parented.carrierEquiv (bodies c d e K σ) z ⁻¹' D (Parented.parent (bodies c d e K σ) z)

theorem backgroundRow_of_witness (D : ∀ y,Set (A y)) (hDx : D x=(↑B : Set (A x)))
    (r : K.relations) {l : ℕ} (Q : System (SplitVariable.Variable x)
      (fun z => A (SplitVariable.parent x z)) l)
    (a : Fin 2 → B)
    (ha : ∃ s∈Q.restrictedSolutions (fun z => D (SplitVariable.parent x z)),
      ∀ i,s (shared σ i)=(a i).val)
    (hother : ∀ j : K.relations,j≠r → a∈(K.cover j).relation (fun _ => B)) :
    (fun i => (a i).val)∈backgroundRowRelation (A := fun z => A (SplitVariable.parent x z))
      (shared σ) (fun j => (bodies c d e K σ j).bundle) r Q (rowDomains c d e K σ D) := by
  classical
  obtain ⟨s,hs,hsfree⟩ := ha
  have hex (j : K.relations) : ∃ u∈(bodies c d e K σ j).system.Solutions,
      (∀ q,copyEquiv (A := fun z => A (SplitVariable.parent x z)) (shared σ)
        (fun j => (bodies c d e K σ j).bundle) j q (u q)∈
          rowDomains c d e K σ D
            (copyName (A := fun z => A (SplitVariable.parent x z)) (shared σ)
              (fun j => (bodies c d e K σ j).bundle) j q)) ∧
      (j≠r → ∀ i,(bodies c d e K σ j).bundle.boundaryEquiv i
        (u ((bodies c d e K σ j).free i))=(a i).val) := by
    by_cases hj : j=r
    · obtain ⟨hsol,hdom⟩ := constant_body_row c d e K σ D hDx j (a 0)
      exact ⟨fun _ => (a 0).val,hsol,hdom,fun h => (h hj).elim⟩
    · obtain ⟨u,hu,hdom,hfree⟩ := (bodyRowRelation_iff c d e K σ D hDx j a).mpr (hother j hj)
      exact ⟨u,hu,hdom,fun _ => hfree⟩
  choose rows hsol hdom hfree using hex
  let t := assemble (A := fun z => A (SplitVariable.parent x z)) (shared σ)
    (fun j => (bodies c d e K σ j).bundle) s rows
  have htD : ∀ z,t z∈rowDomains c d e K σ D z := by
    apply assemble_respects (shared σ) (fun j => (bodies c d e K σ j).bundle)
      (rowDomains c d e K σ D) s
    · exact hs.2
    · exact hdom
  refine ⟨t,⟨?_,htD⟩,?_⟩
  · apply (selectedBackground_solutions_iff (shared σ)
      (fun j => (bodies c d e K σ j).bundle) r Q t).mpr
    constructor
    · intro j hj
      rw [readBody_assemble_at (shared σ) (fun j => (bodies c d e K σ j).bundle) s rows j]
      · exact hsol j
      · intro i
        exact (hfree j hj i).trans (hsfree i).symm
    · exact hs.1
  · exact hsfree

end ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily
