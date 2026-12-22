import ImpDichotomy.CSP.SplitCongruenceFamilyUnsat
import ImpDichotomy.CSP.CongruenceMergeFamilies

/-! # Literal selected-family replacement membership yields the actual three-copy contradiction -/

namespace ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily

open Algebra Relations OrbitCover FreeSystemGluing

variable {X : Type} [DecidableEq X] [Fintype X] {A : X → Type} {x : X} [Fintype (A x)]
    {k : ℕ} {w : (Fin k → A x) → A x}
    (c d e : OperationCongruence w) {B : Finset (A x)} {U : Set (Fin 2 → B)}
    (K : KeyFamily (CongruenceMerge.problem c d e) (fun _ => B) CongruenceMerge.boundary U)
    (σ : Fin 2≃Fin 2) [DecidableEq (Parented.Variables (bodies c d e K σ))]

theorem replacement_disjoint_of_threeCopy_unsat
    (D : ∀ y,Set (A y)) (hDx : D x=(↑B : Set (A x)))
    (r : K.relations) {l : ℕ} (Q : System (SplitVariable.Variable x)
      (fun z => A (SplitVariable.parent x z)) l)
    (hQ : ∀ a∈U,∃ s∈Q.restrictedSolutions (fun z => D (SplitVariable.parent x z)),
      ∀ i,s (shared σ i)=(a i).val)
    (S : Set (Fin 2)) [DecidablePred (fun i => i∈S)]
    (hcopy : (NativeParallelogram.replacement (Parented.body (bodies c d e K σ) r)
        (Parented.background (bodies c d e K σ) r Q)
        (selectedFree (A := fun z => A (SplitVariable.parent x z)) (shared σ)
          (fun j => (bodies c d e K σ j).bundle) r)
        (sharedCorners (A := fun z => A (SplitVariable.parent x z)) (shared σ)
          (fun j => (bodies c d e K σ j).bundle) r S)).restrictedSolutions
      (fun z => D (Parented.parent (bodies c d e K σ)
        (NativeParallelogram.parent (selectedFree (A := fun z => A (SplitVariable.parent x z))
          (shared σ) (fun j => (bodies c d e K σ j).bundle) r) z)))=∅) :
    Disjoint U ((K.threeCopyReplacement r S).relation (fun _ => B)) := by
  classical
  apply Set.disjoint_left.mpr
  intro a ha hnew
  rw [K.threeCopyReplacement_relation CongruenceMerge.boundary_injective r S] at hnew
  have hback := backgroundRow_of_witness c d e K σ D hDx r Q a (hQ a ha) hnew.2
  have hPE : (fun i => (a i).val)∈parallelogramExtension
      (bodyRowRelation (A := fun z => A (SplitVariable.parent x z)) (shared σ)
        (fun j => (bodies c d e K σ j).bundle) r (rowDomains c d e K σ D)) S := by
    obtain ⟨b,hab,hba,hb⟩ := hnew.1
    have hval (a b : Fin 2 → B) :
        (fun i => ((splice S a b) i).val)=splice S (fun i => (a i).val) (fun i => (b i).val) := by
      funext i
      by_cases hi : i∈S <;> simp [splice,hi]
    refine ⟨fun i => (b i).val,?_,?_,(bodyRowRelation_iff c d e K σ D hDx r b).mpr hb⟩
    · have h := (bodyRowRelation_iff c d e K σ D hDx r (splice S a b)).mpr hab
      rwa [hval] at h
    · have h := (bodyRowRelation_iff c d e K σ D hDx r (splice S b a)).mpr hba
      rwa [hval] at h
  have hd := Parented.selected_boundary_disjoint_of_threeCopy_unsat (bodies c d e K σ)
    (shared_injective σ) r Q (fun z => D (Parented.parent (bodies c d e K σ) z)) S hcopy
  exact Set.disjoint_left.mp hd hback hPE

end ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily
