import ImpDichotomy.CSP.SplitCongruenceFamilyBackground
import ImpDichotomy.CSP.ParentedGluedThreeCopies

/-! # Literal incompatibility of the actual whole congruence-cover conjunction -/

namespace ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily

open Algebra Relations OrbitCover FreeSystemGluing

variable {X : Type} [DecidableEq X] [Fintype X] {A : X → Type} {x : X} [Fintype (A x)]
    {k : ℕ} {w : (Fin k → A x) → A x}
    (c d e : OperationCongruence w) {B : Finset (A x)} {U : Set (Fin 2 → B)}
    (K : KeyFamily (CongruenceMerge.problem c d e) (fun _ => B) CongruenceMerge.boundary U)
    (σ : Fin 2≃Fin 2)

theorem whole_unsatisfiable (D : ∀ y,Set (A y)) (hDx : D x=(↑B : Set (A x)))
    (r : K.relations) {l : ℕ} (Q : System (SplitVariable.Variable x)
      (fun z => A (SplitVariable.parent x z)) l)
    (hQ : ∀ a : Fin 2 → B,
      (∃ s∈Q.restrictedSolutions (fun z => D (SplitVariable.parent x z)),
        ∀ i,s (shared σ i)=(a i).val) → a∈U) :
    (NativeParallelogram.whole (Parented.body (bodies c d e K σ) r)
      (Parented.background (bodies c d e K σ) r Q)).restrictedSolutions
        (fun z => D (Parented.parent (bodies c d e K σ) z))=∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hparts := (NativeParallelogram.whole_solutions_iff _ _ t).mp ht.1
  let raw := fun z => (Parented.carrierEquiv (bodies c d e K σ) z).symm (t z)
  have hrawD : ∀ z,Parented.carrierEquiv (bodies c d e K σ) z (raw z)∈
      D (Parented.parent (bodies c d e K σ) z) := by
    intro z
    simpa only [raw,Equiv.apply_symm_apply] using ht.2 z
  have hbody : readBody (A := fun z => A (SplitVariable.parent x z)) (shared σ)
      (fun j => (bodies c d e K σ j).bundle) r raw∈(bodies c d e K σ r).system.Solutions :=
    (selectedBody_solutions_iff _ _ r raw).mp ((Parented.codeSystem_solution_iff _ _ t).mp hparts.1)
  have hback := (selectedBackground_solutions_iff (shared σ)
    (fun j => (bodies c d e K σ j).bundle) r Q raw).mp
      ((Parented.codeSystem_solution_iff _ _ t).mp hparts.2)
  have hbackgroundD := Parented.readBackground_respects (bodies c d e K σ) D raw hrawD
  let a : Fin 2 → B := fun i => ⟨raw (.inl (shared σ i)),by
    have hi := hbackgroundD (shared σ i)
    change raw (.inl (shared σ i))∈D x at hi
    rwa [hDx] at hi⟩
  have ha : a∈U := hQ a ⟨readBackground (A := fun z => A (SplitVariable.parent x z))
    (shared σ) (fun j => (bodies c d e K σ j).bundle) raw,⟨hback.2,hbackgroundD⟩,fun _ => rfl⟩
  apply K.impossible
  refine ⟨a,ha,?_⟩
  intro j
  apply (bodyRowRelation_iff c d e K σ D hDx j a).mp
  refine ⟨readBody (A := fun z => A (SplitVariable.parent x z)) (shared σ)
    (fun j => (bodies c d e K σ j).bundle) j raw,?_,?_,?_⟩
  · by_cases hj : j=r
    · subst j
      exact hbody
    · exact hback.1 j hj
  · apply (Parented.copied_row_domains_iff (bodies c d e K σ) D j _).mpr
    exact Parented.readBody_respects (bodies c d e K σ) D raw hrawD j
  · exact boundary_readBody (A := fun z => A (SplitVariable.parent x z)) (shared σ) (fun j => (bodies c d e K σ j).bundle) raw j

end ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily
