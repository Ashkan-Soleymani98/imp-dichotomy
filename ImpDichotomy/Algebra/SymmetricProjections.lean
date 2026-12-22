import ImpDichotomy.Algebra.HomogeneousReplacement

/-! Full deletion projections of a symmetric relation are conjugate. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n : ℕ}

theorem TotallySymmetric.full_projection_of_first_full
    {R : Set (Fin (n + 1) → D)} (hsym : TotallySymmetric R)
    (hfirst : ((fun a : Fin (n + 1) → D => Fin.init a) '' R) = Set.univ)
    (e : Fin n → Fin (n + 1)) (he : Function.Injective e) :
    ((fun a : Fin (n + 1) → D => fun i => a (e i)) '' R) = Set.univ := by
  classical
  obtain ⟨j, hj⟩ := exists_coordinate_not_in_range e
  have hjrange : j ∉ Set.range e := by rintro ⟨q, rfl⟩; exact hj q rfl
  let perm : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective (Fin.snoc e j)
    ⟨Fin.snoc_injective_of_injective he hjrange,
      Finite.surjective_of_injective (Fin.snoc_injective_of_injective he hjrange)⟩
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a _
  have hamem : a ∈ (fun b : Fin (n + 1) → D => Fin.init b) '' R := hfirst.symm ▸ Set.mem_univ _
  obtain ⟨b, hb, hba⟩ := hamem
  refine ⟨fun i => b (perm.symm i), hsym b hb perm.symm, ?_⟩
  funext i
  have hei : e i = perm i.castSucc := by
    change e i = (Fin.snoc e j : Fin (n + 1) → Fin (n + 1)) i.castSucc
    simp only [Fin.snoc_castSucc]
  change b (perm.symm (e i)) = a i
  rw [hei, perm.symm_apply_apply]
  exact congrFun hba i

end ImpDichotomy.Algebra.OperationClone
