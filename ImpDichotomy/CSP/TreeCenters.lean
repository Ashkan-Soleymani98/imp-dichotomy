import ImpDichotomy.CSP.TreeAbsorption
import ImpDichotomy.CSP.CenterProjection

/-!
# Central domains defined by nonempty tree restrictions

This proves the center-type conclusion in Case 1 of Zhuk Theorem 9.2.
The nonemptiness of the tree restriction is an explicit hypothesis; it is
not substituted for the separate essentiality/strategy argument that rules
out Case 2. The output is an actual finite-partner center certificate in
the original root-domain algebra.
-/

namespace ImpDichotomy.CSP.ScopedInstance.PropagationTree

open Algebra AlgebraicReductions

variable {X D : Type} {r : ℕ} {P : ScopedInstance X D}

theorem accepts_isCenter_of_nonempty {w : (Fin r → D) → D}
    (hw : IsSpecialWeakNearUnanimity w) (A B : Domains X D)
    (hs : (P.withDomains A).IsOneConsistent)
    (hA : ∀ x, IsSubuniverse w (A x : Set D))
    (hBA : ∀ x, B x ⊆ A x)
    (hB : ∀ x ∈ P.vars,
      IsCenter (restrictedOperation (hA x)) {a : (A x : Set D) | a.val ∈ B x})
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {x : X} (T : PropagationTree P x) (hx : x ∈ P.vars)
    (hne : ∃ a, T.Accepts B a) :
    IsCenter (restrictedOperation (hA x)) {a : (A x : Set D) | T.Accepts B a.val} := by
  classical
  letI : Fintype T.Variables := Fintype.ofFinite _
  let R : Set (T.Variables → D) := {φ | T.IsSolution A φ}
  have hR : IsSubuniverse (powerOperation w) R := T.solution_relation_closed hA hconstraints
  have hRin : ∀ φ ∈ R, ∀ v, φ v ∈ A (T.parent v) :=
    fun _ hφ v => hφ.respects_domains v
  have hsub : ∀ v, ∀ a ∈ A (T.parent v), ∃ φ ∈ R, φ v = a :=
    fun v a ha => T.exists_assignment_at hs v a ha
  obtain ⟨φ₀, hφ₀⟩ := (T.has_solution_iff B).mpr hne
  have hφ₀A : T.IsSolution A φ₀ := hφ₀.change_domains
    (fun v => hBA (T.parent v) (hφ₀.respects_domains v))
  have hφ₀B : ∀ v, φ₀ v ∈ B (T.parent v) := fun v => hφ₀.respects_domains v
  have hcenter := center_coordinate_projection_of_nonempty hw
    (fun v => (A (T.parent v) : Set D)) (fun v => (B (T.parent v) : Set D))
    (fun v => hA (T.parent v)) (fun v => hB _ (T.parent_mem_vars hx v))
    R hR hRin hsub ⟨φ₀, hφ₀A, hφ₀B⟩ T.rootVariable
  have hroot : T.parent T.rootVariable = x := T.parent_rootVariable
  change IsCenter (restrictedOperation (hA (T.parent T.rootVariable)))
    {a : (A (T.parent T.rootVariable) : Set D) |
      ∃ φ ∈ R, φ T.rootVariable = a.val ∧ ∀ v, φ v ∈ B (T.parent v)} at hcenter
  rw [hroot] at hcenter
  have heq : {a : (A x : Set D) | T.Accepts B a.val} =
      {a : (A x : Set D) | ∃ φ ∈ R, φ T.rootVariable = a.val ∧
        ∀ v, φ v ∈ B (T.parent v)} := by
    ext a
    constructor
    · intro ha
      obtain ⟨φ, hφ, hroot⟩ := (T.accepts_iff_exists_assignment B a.val).mp ha
      exact ⟨φ, hφ.change_domains (fun v => hBA _ (hφ.respects_domains v)), hroot,
        fun v => hφ.respects_domains v⟩
    · rintro ⟨φ, hφ, hroot, hφB⟩
      exact (T.accepts_iff_exists_assignment B a.val).mpr
        ⟨φ, hφ.change_domains hφB, hroot⟩
  rw [heq]
  exact hcenter

end ImpDichotomy.CSP.ScopedInstance.PropagationTree
