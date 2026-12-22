import ImpDichotomy.Algebra.CoordinateHyperplanes

/-! Two independent coordinate equalities remove two free coordinates. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] {n : ℕ}

theorem doubleHyperplane_ncard (i j k l : Fin (n + 2))
    (hij : i ≠ j) (hkj : k ≠ j) (hlj : l ≠ j) (hkl : k ≠ l) :
    (coordinateHyperplane (D := D) i j ∩ coordinateHyperplane k l).ncard =
      Fintype.card D ^ n := by
  classical
  obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hkj
  obtain ⟨l₀, hl₀⟩ := Fin.exists_succAbove_eq hlj
  have hkl₀ : k₀ ≠ l₀ := by
    intro heq
    exact hkl (hk₀.symm.trans ((congrArg j.succAbove heq).trans hl₀))
  let E := coordinateHyperplaneEquiv (D := D) i j hij
  let split : ↥(coordinateHyperplane (D := D) i j ∩ coordinateHyperplane k l) ≃
      {a : coordinateHyperplane (D := D) i j // a.val k = a.val l} := {
    toFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
    invFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hrestrict (a : coordinateHyperplane (D := D) i j) :
      a.val k = a.val l ↔ E a k₀ = E a l₀ := by
    change a.val k = a.val l ↔ a.val (j.succAbove k₀) = a.val (j.succAbove l₀)
    rw [hk₀, hl₀]
  let restrict := E.subtypeEquiv
    (p := fun a : coordinateHyperplane (D := D) i j => a.val k = a.val l)
    (q := fun b : Fin (n + 1) → D => b k₀ = b l₀) hrestrict
  let equiv := split.trans (restrict.trans (coordinateHyperplaneEquiv (D := D) k₀ l₀ hkl₀))
  have hcard := Nat.card_congr equiv
  rw [← Nat.card_coe_set_eq]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin] using hcard

end ImpDichotomy.Algebra.OperationClone
