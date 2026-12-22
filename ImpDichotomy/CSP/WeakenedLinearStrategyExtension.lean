import ImpDichotomy.CSP.LinearStrategyCornerExtension
import ImpDichotomy.CSP.WeakenedParallelogramCorners
import ImpDichotomy.CSP.ScopedDomainSystems

/-! # The actual weakened-constraint linear step in source 9.8

The native constraint uses exactly the original typed domain carriers.
Its all-weaker assignment gives literal three-corner witnesses. The
checked strategy mixing theorem then places an actual row of the old
constraint in the new linear classes. This does not assume the final
stage is one-consistent or satisfiable.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Relations

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance X D}

def nativeConstraint (S : ReductionStrategy P w) (c : ScopedConstraint X D) (hc : c∈P.constraints) :
    Heterogeneous.Constraint P.vars (fun x => ((S.stages 0).domains x.val : Set D)) where
  Index := c.scope
  enumeration := inferInstance
  scope := fun i => ⟨i.val,P.scopes_subset c hc i.property⟩
  relation := S.coordinateTable c

theorem nativeConstraint_eq_domainConstraint (S : ReductionStrategy P w)
    (j : Fin P.constraints.length) :
    S.nativeConstraint (P.constraints.get j) (List.get_mem _ j)=
      (P.domainSystem (S.stages 0)).constraint j := rfl

theorem nativeConstraint_scope_injective (S : ReductionStrategy P w)
    (c : ScopedConstraint X D) (hc : c∈P.constraints) :
    Function.Injective (S.nativeConstraint c hc).scope := by
  change Function.Injective (fun i : c.scope => (⟨i.val,P.scopes_subset c hc i.property⟩ : P.vars))
  intro i j hij
  exact Subtype.ext (congrArg (fun x : P.vars => x.val) hij)

theorem nativeConstraint_compatible (S : ReductionStrategy P w)
    (c : ScopedConstraint X D) (hc : c∈P.constraints)
    (hclosed : IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D))) :
    (S.nativeConstraint c hc).Compatible (fun x => (S.stages 0).operation x.val) :=
  S.coordinateTable_closed c hclosed

theorem table_nonempty_in_linear_classes_of_allWeaker
    (S : ReductionStrategy P w) (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (c : ScopedConstraint X D) (hc : c∈P.constraints)
    (hclosed : IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (α : ∀ x : P.vars, ((S.stages 0).domains x.val : Set D))
    (hα : ∀ x : P.vars, (α x).val∈(S.stages (Fin.last S.length)).domains x.val)
    (hweak : α∈(S.nativeConstraint c hc).allWeaker (fun x => (S.stages 0).operation x.val))
    (hno : ∀ x∈P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x))
    (hnc : ∀ x∈P.vars, NoProperCenter ((S.stages (Fin.last S.length)).operation x))
    (free : Finset c.scope) (hnot : ¬ParallelogramAt (S.coordinateTable c) (free : Set c.scope)) :
    ∃ u∈c.table,
      c.Admissible (P.linearClassReduction (S.stages (Fin.last S.length))
        (fun x => (α x).val) hα hw.1.1).domains u := by
  classical
  letI : ∀ x : P.vars, Nonempty ((S.stages 0).domains x.val : Set D) := fun x => ⟨α x⟩
  let A := S.stages (Fin.last S.length)
  let B := P.linearClassReduction A (fun x => (α x).val) hα hw.1.1
  have hmin : IsMinimalReductionOfType P .linear A B :=
    P.linearClassReduction_minimal A (fun x => (α x).val) hα hw.1.1 hr hno hnc
  obtain ⟨b,hab,hba,hbb⟩ := Heterogeneous.Constraint.allWeaker_three_corners
    (S.nativeConstraint c hc) (fun x => (S.stages 0).operation x.val)
    (S.nativeConstraint_scope_injective c hc) (S.nativeConstraint_compatible c hc hclosed)
    α hweak (free : Set c.scope) hnot
  let a : ∀ i, S.coordinateCarrier (fun i : c.scope => i.val) i :=
    fun i => α ⟨i.val,P.scopes_subset c hc i.property⟩
  have ha : ∀ i, (a i).val∈B.domains i.val := fun i =>
    P.linearClassReduction_contains A (fun x => (α x).val) hα hw.1.1
      ⟨i.val,P.scopes_subset c hc i.property⟩
  exact S.table_nonempty_of_linear_corners hw hr c hc hclosed B hmin.1 free a b ha hba hab hbb

theorem exists_linear_class_extension_of_weakening
    (S : ReductionStrategy P w) (hS : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (c : ScopedConstraint X D) (hc : c∈P.constraints)
    (htables : ∀ d∈P.constraints, IsSubuniverse (powerOperation w) (d.table : Set (d.scope → D)))
    (α : ∀ x : P.vars, ((S.stages 0).domains x.val : Set D))
    (hα : ∀ x : P.vars, (α x).val∈(S.stages (Fin.last S.length)).domains x.val)
    (hweak : α∈(S.nativeConstraint c hc).allWeaker (fun x => (S.stages 0).operation x.val))
    (hothers : ∀ d hd, d≠c → P.Satisfies (fun x => (α x).val) d hd)
    (hno : ∀ x∈P.vars, NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x))
    (hnc : ∀ x∈P.vars, NoProperCenter ((S.stages (Fin.last S.length)).operation x))
    (hproper : ∃ x∈P.vars, linearKernel ((S.stages (Fin.last S.length)).operation x)≠⊤)
    (free : Finset c.scope) (hnot : ¬ParallelogramAt (S.coordinateTable c) (free : Set c.scope)) :
    ∃ T : ReductionStrategy P w, T.IsMinimal ∧ T.length=S.length+1 ∧
      T.stages (Fin.last T.length)=P.linearClassReduction (S.stages (Fin.last S.length))
        (fun x => (α x).val) hα hw.1.1 ∧
      DomainProfile.domainRank P.vars (T.stages (Fin.last T.length)).domains <
        DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains := by
  classical
  apply S.exists_minimal_linear_class_extension hS hw hr (fun x => (α x).val) hα
    hno hnc hproper htables
  intro d hd
  by_cases hdc : d=c
  · subst d
    exact S.table_nonempty_in_linear_classes_of_allWeaker hw hr c hc (htables c hc)
      α hα hweak hno hnc free hnot
  · refine ⟨(fun i : d.scope => (α ⟨i.val,P.scopes_subset d hd i.property⟩).val),
      hothers d hd hdc,?_⟩
    intro i
    exact P.linearClassReduction_contains (S.stages (Fin.last S.length))
      (fun x => (α x).val) hα hw.1.1 ⟨i.val,P.scopes_subset d hd i.property⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
