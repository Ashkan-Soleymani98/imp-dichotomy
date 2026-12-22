import ImpDichotomy.CSP.StructuralTransport

/-! # Intersections of actual nonabsorbing structural domain families -/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}

def ClosedDomains.inter (B C : ClosedDomains (X := X) w) : ClosedDomains (X := X) w :=
  ⟨fun x => B.domains x ∩ C.domains x, fun x args hargs => Finset.mem_inter.mpr
    ⟨B.closed x args (fun j => (Finset.mem_inter.mp (hargs j)).1),
      C.closed x args (fun j => (Finset.mem_inter.mp (hargs j)).2)⟩⟩

theorem ClosedDomains.inter_subset_left (B C : ClosedDomains (X := X) w) :
    B.subset (B.inter C) := fun _ => Finset.inter_subset_left

theorem ClosedDomains.inter_subset_right (B C : ClosedDomains (X := X) w) :
    C.subset (B.inter C) := fun _ => Finset.inter_subset_right

theorem ClosedDomains.relative_inter (A B C : ClosedDomains (X := X) w) (x : X) :
    A.relative (B.inter C) x = A.relative B x ∩ A.relative C x := by
  ext a
  exact Finset.mem_inter

theorem HasReductionType.inter_of_nonempty {P : ScopedInstance X D}
    {kind : ReductionKind} {A B C : ClosedDomains (X := X) w}
    (hB : HasReductionType P kind A B) (hC : HasReductionType P kind A C)
    (habs : kind ≠ .absorbing)
    (hne : ∀ x ∈ P.vars, (B.domains x ∩ C.domains x).Nonempty) :
    HasReductionType P kind A (B.inter C) := by
  have hsub : A.subset (B.inter C) := fun x => Finset.inter_subset_left.trans (hB.1 x)
  cases kind with
  | absorbing => exact (habs rfl).elim
  | central =>
      refine ⟨hsub, ?_⟩
      intro x hx
      rw [A.relative_inter]
      have hne' : (A.relative B x ∩ A.relative C x).Nonempty := by
        obtain ⟨a, ha⟩ := hne x hx
        exact ⟨⟨a, hB.1 x (Finset.mem_inter.mp ha).1⟩,
          (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
      exact (hB.2 x hx).inter_of_nonempty (hC.2 x hx) hne'
  | pc =>
      refine ⟨hsub, ?_⟩
      intro x hx
      refine ⟨(hB.2 x hx).1, (hB.2 x hx).2.1, ?_⟩
      rw [A.relative_inter]
      exact (hB.2 x hx).2.2.inter (hC.2 x hx).2.2
  | linear =>
      refine ⟨hsub, ?_⟩
      intro x hx
      refine ⟨(hB.2 x hx).1, (hB.2 x hx).2.1, ?_⟩
      rw [A.relative_inter]
      exact (hB.2 x hx).2.2.inter (hC.2 x hx).2.2

end ImpDichotomy.CSP.ScopedInstance
