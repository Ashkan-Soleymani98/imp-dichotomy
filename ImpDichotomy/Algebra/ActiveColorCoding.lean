import ImpDichotomy.Algebra.ActiveColorCoordinates

/-! Actual color-product coordinates on the carrier, from the fiber theorem. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

structure ActiveColorCoding (f : (J → Fin (n + 1)) → D) where
  equiv : D ≃ ({t : J // ActiveColorColumn f t} → Fin (n + 1))
  map_eq : ∀ a t, equiv (f a) t = a t.val

noncomputable def activeColorCoding
    (f : (J → Fin (n + 1)) → D) (hsurj : Function.Surjective f)
    (hsep : ∀ a b t, ActiveColorColumn f t → a t ≠ b t → f a ≠ f b) :
    ActiveColorCoding f := by
  classical
  let preimage : D → J → Fin (n + 1) := fun d => Classical.choose (hsurj d)
  have hpreimage (d : D) : f (preimage d) = d := Classical.choose_spec (hsurj d)
  let chart : D → ({t : J // ActiveColorColumn f t} → Fin (n + 1)) :=
    fun d t => preimage d t.val
  have hchart (a : J → Fin (n + 1)) (t : {t : J // ActiveColorColumn f t}) :
      chart (f a) t = a t.val := by
    by_contra hne
    exact hsep (preimage (f a)) a t.val t.property hne (hpreimage (f a))
  have hinj : Function.Injective chart := by
    intro d e hde
    have heq := eq_of_agree_on_active f (preimage d) (preimage e) (fun t ht => congrFun hde ⟨t, ht⟩)
    exact (hpreimage d).symm.trans (heq.trans (hpreimage e))
  have hsurjchart : Function.Surjective chart := by
    intro values
    let a : J → Fin (n + 1) := fun t => if ht : ActiveColorColumn f t then values ⟨t, ht⟩ else 0
    refine ⟨f a, ?_⟩
    funext t
    rw [hchart]
    simp only [a, dif_pos t.property]
  exact ⟨Equiv.ofBijective chart ⟨hinj, hsurjchart⟩, hchart⟩

theorem activeColorColumns_nonempty [Nontrivial D]
    (f : (J → Fin (n + 1)) → D) (hsurj : Function.Surjective f) :
    ∃ t, ActiveColorColumn f t := by
  classical
  by_contra hnone
  push_neg at hnone
  obtain ⟨d, e, hde⟩ := exists_pair_ne D
  obtain ⟨a, ha⟩ := hsurj d
  obtain ⟨b, hb⟩ := hsurj e
  exact hde (ha.symm.trans ((eq_of_agree_on_active f a b (fun t ht => False.elim (hnone t ht))).trans hb))

end ImpDichotomy.Algebra.OperationClone
