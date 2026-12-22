import ImpDichotomy.CSP.RepeatedTreePropagation
import ImpDichotomy.CSP.SingleCoordinateRestrictions

/-!
# Central and PC same-parent tree intersections

These are the two cases of Zhuk Corollary 8.26.1, with the actual nonempty
subuniverse witness explicit. The PC case keeps the source's hypothesis
that every final domain has no proper binary absorber or center.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem single_coordinate_tree_intersection (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) {x : Fin n} (T : PropagationTree P x) (hx : x ∈ P.vars)
    (u v : T.Variables) (hparent : T.parent u = T.parent v)
    (C : Set ((S.stages (Fin.last S.length)).domains (T.parent u) : Set D))
    (hC : IsSubuniverse ((S.stages (Fin.last S.length)).operation (T.parent u)) C)
    (hCne : C.Nonempty) {kind : ReductionKind} (hkind : kind ≠ .linear)
    (hB : HasReductionType P kind (S.stages (Fin.last S.length))
      ((S.stages (Fin.last S.length)).restrictCoordinate (T.parent u) C hC)) :
    ∃ φ : T.Variables → D, T.IsSolution (S.stages (Fin.last S.length)).domains φ ∧
      (∃ a ∈ C, a.val = φ u) ∧ ∃ a ∈ C, a.val = φ v := by
  let A := S.stages (Fin.last S.length)
  let B := A.restrictCoordinate (T.parent u) C hC
  have hAne : ∀ y ∈ P.vars, (A.domains y).Nonempty := S.nonempty (Fin.last S.length)
  have hBne : ∀ y ∈ P.vars, (B.domains y).Nonempty :=
    A.restrictCoordinate_nonempty hAne (T.parent u) C hC hCne
  obtain ⟨φ, hφ, hu, hv⟩ := S.tree_same_parent_intersection hw hr hconstraints hcycle B hB
    hBne hkind T hx u v hparent
  rw [← hparent] at hv
  exact ⟨φ, hφ, (A.mem_restrictCoordinate_self _ C hC _).mp hu,
    (A.mem_restrictCoordinate_self _ C hC _).mp hv⟩

theorem center_tree_pair_intersection (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) {x : Fin n} (T : PropagationTree P x) (hx : x ∈ P.vars)
    (u v : T.Variables) (hparent : T.parent u = T.parent v)
    (C : Set ((S.stages (Fin.last S.length)).domains (T.parent u) : Set D))
    (hC : IsCenter ((S.stages (Fin.last S.length)).operation (T.parent u)) C)
    (hCne : C.Nonempty) :
    ∃ φ : T.Variables → D, T.IsSolution (S.stages (Fin.last S.length)).domains φ ∧
      (∃ a ∈ C, a.val = φ u) ∧ ∃ a ∈ C, a.val = φ v := by
  exact S.single_coordinate_tree_intersection hw hr hconstraints hcycle T hx u v hparent C hC.closed
    hCne (by decide : ReductionKind.central ≠ .linear)
    ((S.stages (Fin.last S.length)).restrictCoordinate_central hw
      (S.nonempty (Fin.last S.length)) (T.parent u) C hC)

theorem pc_tree_pair_intersection (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (hno : ∀ y ∈ P.vars,
      NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation y) ∧
        NoProperCenter ((S.stages (Fin.last S.length)).operation y))
    {x : Fin n} (T : PropagationTree P x) (hx : x ∈ P.vars)
    (u v : T.Variables) (hparent : T.parent u = T.parent v)
    (C : Set ((S.stages (Fin.last S.length)).domains (T.parent u) : Set D))
    (hC : IsPCSubuniverse ((S.stages (Fin.last S.length)).operation (T.parent u)) C)
    (hCne : C.Nonempty) :
    ∃ φ : T.Variables → D, T.IsSolution (S.stages (Fin.last S.length)).domains φ ∧
      (∃ a ∈ C, a.val = φ u) ∧ ∃ a ∈ C, a.val = φ v := by
  let hclosed := hC.closed (restrictedOperation_idempotent _ hw.1.1)
  exact S.single_coordinate_tree_intersection hw hr hconstraints hcycle T hx u v hparent C hclosed
    hCne (by decide : ReductionKind.pc ≠ .linear)
    ((S.stages (Fin.last S.length)).restrictCoordinate_pc hw hno (T.parent u) C hC)

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
