import ImpDichotomy.CSP.SplitCongruenceFamilyBackground

/-! # Literal subdirect supports of a selected congruence body -/

namespace ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily

open Algebra Relations OrbitCover FreeSystemGluing

variable {X : Type} [DecidableEq X] [Fintype X] {A : X → Type} {x : X} [Fintype (A x)]
    {k : ℕ} {w : (Fin k → A x) → A x}
    (c d e : OperationCongruence w) {B : Finset (A x)} {U : Set (Fin 2 → B)}
    (K : KeyFamily (CongruenceMerge.problem c d e) (fun _ => B) CongruenceMerge.boundary U)
    (σ : Fin 2≃Fin 2)

theorem selected_body_pointwise_support (D : ∀ y,Set (A y))
    (hD : ∀ y,(D y).Nonempty) (hDx : D x=(↑B : Set (A x))) (r : K.relations) :
    ∀ z (a : A (Parented.parent (bodies c d e K σ) z)),
      a∈D (Parented.parent (bodies c d e K σ) z) →
      ∃ t∈(Parented.body (bodies c d e K σ) r).restrictedSolutions
        (fun z => D (Parented.parent (bodies c d e K σ) z)),t z=a := by
  classical
  have hne : ∀ z,(rowDomains c d e K σ D z).Nonempty := by
    intro z
    obtain ⟨a,ha⟩ := hD (Parented.parent (bodies c d e K σ) z)
    refine ⟨(Parented.carrierEquiv (bodies c d e K σ) z).symm a,?_⟩
    change Parented.carrierEquiv (bodies c d e K σ) z
      ((Parented.carrierEquiv (bodies c d e K σ) z).symm a)∈D (Parented.parent (bodies c d e K σ) z)
    simpa only [Equiv.apply_symm_apply] using ha
  obtain ⟨b,hb⟩ := hD x
  have hbB : b∈B := by rwa [hDx] at hb
  have hbody := constant_body_row c d e K σ D hDx r ⟨b,hbB⟩
  have hraw := selectedBody_pointwise_support (A := fun z => A (SplitVariable.parent x z))
    (shared σ) (fun j => (bodies c d e K σ j).bundle) (shared_injective σ) r
    (rowDomains c d e K σ D) hne
    ⟨fun _ => b,hbody.1,hbody.2⟩
  have hraw' : ∀ z (a : Carrier (A := fun z => A (SplitVariable.parent x z))
      (shared σ) (fun j => (bodies c d e K σ j).bundle) z),
      a∈rowDomains c d e K σ D z →
      ∃ t∈(selectedBody (A := fun z => A (SplitVariable.parent x z))
        (shared σ) (fun j => (bodies c d e K σ j).bundle) r).restrictedSolutions
          (rowDomains c d e K σ D),t z=a := by
    apply hraw
    intro q a ha
    have haD : a∈D x := (Parented.copyParentEquiv_mem_iff
      (bodies c d e K σ) D r q a).mp ha
    have haB : a∈B := by rwa [hDx] at haD
    obtain ⟨hsol,hdom⟩ := constant_body_row c d e K σ D hDx r ⟨a,haB⟩
    exact ⟨fun _ => a,hsol,hdom,rfl⟩
  intro z a ha
  have ha' : (Parented.carrierEquiv (bodies c d e K σ) z).symm a∈rowDomains c d e K σ D z := by
    change Parented.carrierEquiv (bodies c d e K σ) z
      ((Parented.carrierEquiv (bodies c d e K σ) z).symm a)∈D (Parented.parent (bodies c d e K σ) z)
    simpa only [Equiv.apply_symm_apply] using ha
  obtain ⟨t,ht,htz⟩ := hraw' z ((Parented.carrierEquiv (bodies c d e K σ) z).symm a) ha'
  refine ⟨fun y => Parented.carrierEquiv (bodies c d e K σ) y (t y),⟨?_,ht.2⟩,?_⟩
  · apply (Parented.codeSystem_solution_iff _ _ _).mpr
    simpa only [Equiv.symm_apply_apply] using ht.1
  · change Parented.carrierEquiv (bodies c d e K σ) z (t z)=a
    rw [htz,Equiv.apply_symm_apply]

end ImpDichotomy.CSP.Heterogeneous.SplitCongruenceFamily
