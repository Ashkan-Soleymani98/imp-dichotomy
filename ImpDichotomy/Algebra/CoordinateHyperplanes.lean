import ImpDichotomy.Algebra.NonpowerMinimalRelations
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Coordinate-identification hyperplanes

Deleting one repeated coordinate gives an explicit equivalence with a
smaller full power; deleting two gives the corresponding triple-equality
count. These are the cardinality calculations in Pinsker math/0211420,
Lemmas 2.1.8--2.1.10. Intersecting a minimal non-power invariant with a
coordinate equality has power cardinality, proved by its injective deletion.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n : ℕ}

def coordinateHyperplane (i j : Fin (n + 1)) : Set (Fin (n + 1) → D) :=
  {a | a i = a j}

noncomputable def coordinateHyperplaneEquiv (i j : Fin (n + 1)) (hij : i ≠ j) :
    coordinateHyperplane (D := D) i j ≃ (Fin n → D) := by
  classical
  let i₀ := Classical.choose (Fin.exists_succAbove_eq hij)
  have hi₀ : j.succAbove i₀ = i := Classical.choose_spec (Fin.exists_succAbove_eq hij)
  refine {
    toFun := fun a q => a.val (j.succAbove q)
    invFun := fun a => ⟨Fin.insertNth j (a i₀) a, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · change (Fin.insertNth j (a i₀) a : Fin (n + 1) → D) i =
      (Fin.insertNth j (a i₀) a : Fin (n + 1) → D) j
    rw [← hi₀, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · intro a
    apply Subtype.ext
    change Fin.insertNth j (a.val (j.succAbove i₀)) (fun q => a.val (j.succAbove q)) = a.val
    rw [hi₀, a.property]
    exact Fin.insertNth_self_removeNth j a.val
  · intro a
    funext q
    change (Fin.insertNth j (a i₀) a : Fin (n + 1) → D) (j.succAbove q) = a q
    simp only [Fin.insertNth_apply_succAbove]

theorem coordinateHyperplane_ncard [Fintype D] (i j : Fin (n + 1)) (hij : i ≠ j) :
    (coordinateHyperplane (D := D) i j).ncard = Fintype.card D ^ n := by
  have hcard := Nat.card_congr (coordinateHyperplaneEquiv (D := D) i j hij)
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin] using hcard

theorem tripleHyperplane_ncard [Fintype D] (i j k : Fin (n + 2))
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    ({a : Fin (n + 2) → D | a i = a j ∧ a i = a k} : Set _).ncard =
      Fintype.card D ^ n := by
  classical
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hkj
  have hik₀ : i₀ ≠ k₀ := by
    intro heq
    exact hik (hi₀.symm.trans ((congrArg j.succAbove heq).trans hk₀))
  let E := coordinateHyperplaneEquiv (D := D) i j hij
  let split : ({a : Fin (n + 2) → D | a i = a j ∧ a i = a k} : Set _) ≃
      {a : coordinateHyperplane (D := D) i j // a.val i = a.val k} := {
    toFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
    invFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hrestrict (a : coordinateHyperplane (D := D) i j) :
      a.val i = a.val k ↔ E a i₀ = E a k₀ := by
    change a.val i = a.val k ↔ a.val (j.succAbove i₀) = a.val (j.succAbove k₀)
    rw [hi₀, hk₀]
  let restrict := E.subtypeEquiv
    (p := fun a : coordinateHyperplane (D := D) i j => a.val i = a.val k)
    (q := fun b : Fin (n + 1) → D => b i₀ = b k₀) hrestrict
  let equiv := split.trans (restrict.trans (coordinateHyperplaneEquiv (D := D) i₀ k₀ hik₀))
  have hcard := Nat.card_congr equiv
  rw [← Nat.card_coe_set_eq]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin] using hcard

theorem identified_nonpower_invariant_card_power [Fintype D]
    (C : OperationClone D) {R : Set (Fin (n + 1) → D)} (hR : C.Invariant R)
    (hminimal : ∀ m < n + 1, ∀ S : Set (Fin m → D), C.Invariant S →
      ∃ e : ℕ, S.ncard = Fintype.card D ^ e)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    ∃ e : ℕ, (R ∩ coordinateHyperplane i j).ncard = Fintype.card D ^ e := by
  classical
  let S := R ∩ coordinateHyperplane i j
  let project : (Fin (n + 1) → D) → Fin n → D := fun a q => a (j.succAbove q)
  have hS : C.Invariant S := hR.inter ((isDiagonal_single_equality i j).invariant C)
  have hpower := hminimal n (Nat.lt_succ_self n) (project '' S) (hS.coordinate_image j.succAbove)
  have hinj : Set.InjOn project S := by
    intro a ha b hb hab
    have heq := (coordinateHyperplaneEquiv (D := D) i j hij).injective
      (show (coordinateHyperplaneEquiv (D := D) i j hij) ⟨a, ha.2⟩ =
        (coordinateHyperplaneEquiv (D := D) i j hij) ⟨b, hb.2⟩ from hab)
    exact congrArg Subtype.val heq
  obtain ⟨e, he⟩ := hpower
  exact ⟨e, (Set.ncard_image_of_injOn hinj).symm.trans he⟩

end ImpDichotomy.Algebra.OperationClone
