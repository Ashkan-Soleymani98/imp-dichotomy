import ImpDichotomy.CSP.NextCentralPCAt
import ImpDichotomy.CSP.StructuralDomainIntersections

/-! # Actual one-coordinate refinements inside a structural domain family -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [Fintype D] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}

omit [Fintype D] [DecidableEq D] in
theorem proper_relative_refinement {P : ScopedInstance X D}
    (A G H : ClosedDomains (X := X) w) (x : X) (hx : x ∈ P.vars)
    (C : Set (A.domains x : Set D)) (hsub : C ⊆ A.relative G x)
    (hproper : C ≠ A.relative G x)
    (hH : ∀ d ∈ H.domains x, ∃ a ∈ C, a.val = d) : IsProperReduction P G H := by
  have hnot : ¬ A.relative G x ⊆ C := fun h => hproper (Set.Subset.antisymm hsub h)
  obtain ⟨a, haG, haC⟩ := Set.not_subset.mp hnot
  refine ⟨x, hx, ?_⟩
  intro heq
  have haH : a.val ∈ H.domains x := heq.symm ▸ haG
  obtain ⟨b, hb, hba⟩ := hH a.val haH
  exact haC ((Subtype.ext hba : b = a) ▸ hb)

theorem exists_coordinate_structural_refinement {P : ScopedInstance X D}
    (hw : IsSpecialWeakNearUnanimity w) {kind : ReductionKind}
    (A G : ClosedDomains (X := X) w) (hG : HasReductionType P kind A G)
    (hAne : ∀ y ∈ P.vars, (A.domains y).Nonempty)
    (hGne : ∀ y ∈ P.vars, (G.domains y).Nonempty)
    (habs : kind ≠ .absorbing) (hlin : kind ≠ .linear)
    (x : X) (C : Set (A.domains x : Set D))
    (hC : HasStructuralType kind (A.operation x) C) (hCne : C.Nonempty)
    (hCsub : C ⊆ A.relative G x) :
    ∃ B : ClosedDomains (X := X) w,
      HasReductionType P kind A B ∧ G.subset B ∧
      (∀ y ∈ P.vars, (B.domains y).Nonempty) ∧
      (∀ y, y ≠ x → B.domains y = G.domains y) ∧
      ∀ d ∈ B.domains x, ∃ a ∈ C, a.val = d := by
  classical
  let hclosed := hC.closed (restrictedOperation_isSpecialWeakNearUnanimity _ hw)
  let M := A.restrictCoordinate x C hclosed
  have hM : HasReductionType P kind A M := by
    cases kind with
    | absorbing => exact (habs rfl).elim
    | linear => exact (hlin rfl).elim
    | central => exact A.restrictCoordinate_central hw hAne x C hC
    | pc =>
        exact A.restrictCoordinate_pc hw
          (fun y hy => ⟨(hG.2 y hy).1, (hG.2 y hy).2.1⟩) x C hC
  have hne : ∀ y ∈ P.vars, (G.domains y ∩ M.domains y).Nonempty := by
    intro y hy
    by_cases hyx : y = x
    · subst y
      obtain ⟨a, ha⟩ := hCne
      refine ⟨a.val, Finset.mem_inter.mpr ⟨hCsub ha, ?_⟩⟩
      exact (A.mem_restrictCoordinate_self x C hclosed a.val).mpr ⟨a, ha, rfl⟩
    · obtain ⟨a, ha⟩ := hGne y hy
      refine ⟨a, Finset.mem_inter.mpr ⟨ha, ?_⟩⟩
      have hMy : M.domains y = A.domains y := coordinate_restriction_other_domain A x y C hclosed hyx
      rw [hMy]
      exact hG.1 y ha
  refine ⟨G.inter M, hG.inter_of_nonempty hM habs hne, G.inter_subset_left M, hne, ?_, ?_⟩
  · intro y hy
    change G.domains y ∩ M.domains y = G.domains y
    rw [coordinate_restriction_other_domain A x y C hclosed hy]
    exact Finset.inter_eq_left.mpr (hG.1 y)
  · intro d hd
    exact (A.mem_restrictCoordinate_self x C hclosed d).mp (Finset.mem_inter.mp hd).2

end ImpDichotomy.CSP.ScopedInstance
