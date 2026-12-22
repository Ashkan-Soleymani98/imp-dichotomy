import ImpDichotomy.CSP.NativeComponentLists

/-!
# The selected actual adjacency component is connected

The literal component list is put in bijection with its actual vertices.
Every original adjacency edge is exactly an edge of the selected system,
so the component's native ForkData is connected.  No connectedness
certificate for a supplied subsystem is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

theorem constraintAdjacent_selectConstraints {l : ℕ} (indices : Fin l → Fin m)
    (j r : Fin l) :
    (F.selectConstraints indices).ConstraintAdjacent j r ↔ F.ConstraintAdjacent (indices j) (indices r) := by
  constructor <;> rintro ⟨i, i', ⟨H⟩⟩
  · exact ⟨i, i', ⟨⟨H.same_var, H.bridge, H.isBridge, H.reflexive⟩⟩⟩
  · exact ⟨i, i', ⟨⟨H.same_var, H.bridge, H.isBridge, H.reflexive⟩⟩⟩

noncomputable def componentIndexEquiv (root : Fin m) :
    Fin (F.componentList root).length ≃ F.componentConstraints root :=
  Equiv.ofBijective (fun i => ⟨(F.componentList root).get i,
    (F.mem_componentList root _).mp (List.get_mem _ _)⟩) (by
      constructor
      · intro i j hij
        exact (F.componentList_nodup root).get_inj_iff.mp (congrArg Subtype.val hij)
      · rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((F.mem_componentList root j).mpr hj)
        exact ⟨i, Subtype.ext hi⟩)

theorem componentIndexEquiv_apply_val (root : Fin m) (i : Fin (F.componentList root).length) :
    (F.componentIndexEquiv root i).val = (F.componentList root).get i := rfl

theorem componentIndexEquiv_symm_get (root : Fin m) (j : F.componentConstraints root) :
    (F.componentList root).get ((F.componentIndexEquiv root).symm j) = j.val :=
  congrArg Subtype.val ((F.componentIndexEquiv root).apply_symm_apply j)

theorem componentSubtype_connected (root : Fin m) (a b : F.componentConstraints root) :
    Relation.ReflTransGen (fun x y : F.componentConstraints root =>
      F.ConstraintAdjacent x.val y.val) a b := by
  have hroot : ∀ j : F.componentConstraints root,
      Relation.ReflTransGen (fun x y : F.componentConstraints root =>
        F.ConstraintAdjacent x.val y.val) ⟨root, F.componentConstraints_root root⟩ j := by
    rintro ⟨j, hj⟩
    change Relation.ReflTransGen F.ConstraintAdjacent root j at hj
    induction hj with
    | refl => exact .refl
    | tail hpath hedge ih => exact ih.tail hedge
  have hsym : Symmetric (fun x y : F.componentConstraints root =>
      F.ConstraintAdjacent x.val y.val) := by
    intro x y hxy
    obtain ⟨i, i', h⟩ := hxy
    exact ⟨i', i, h.symm⟩
  exact (Relation.ReflTransGen.symmetric hsym (hroot a)).trans (hroot b)

theorem componentSelection_connected (root : Fin m) :
    (F.selectConstraints (F.componentList root).get).IsConnected := by
  intro i j
  have h := F.componentSubtype_connected root
    (F.componentIndexEquiv root i) (F.componentIndexEquiv root j)
  have hmap := Relation.ReflTransGen.lift (F.componentIndexEquiv root).symm
    (p := (F.selectConstraints (F.componentList root).get).ConstraintAdjacent)
    (fun a b hab => by
      apply (F.constraintAdjacent_selectConstraints (F.componentList root).get _ _).mpr
      rw [F.componentIndexEquiv_symm_get root a, F.componentIndexEquiv_symm_get root b]
      exact hab) h
  simpa only [Equiv.symm_apply_apply] using hmap

end ImpDichotomy.CSP.Heterogeneous.ForkData
