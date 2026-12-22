import ImpDichotomy.CSP.TreeAbsorption
import ImpDichotomy.CSP.PCProjection

/-! # PC domains defined by actual nonempty tree restrictions -/

namespace ImpDichotomy.CSP.ScopedInstance.PropagationTree

open Algebra AlgebraicReductions Relations

variable {X D : Type} [Fintype D] {r : ℕ} {P : ScopedInstance X D}

omit [Fintype D] in
theorem accepts_isPC_of_nonempty {w : (Fin r → D) → D}
    (hw : IsSpecialWeakNearUnanimity w) (A B : Domains X D)
    (hs : (P.withDomains A).IsOneConsistent)
    (hA : ∀ x, IsSubuniverse w (A x : Set D)) (hBA : ∀ x, B x ⊆ A x)
    (hB : ∀ x ∈ P.vars,
      IsPCSubuniverse (restrictedOperation (hA x)) {a : (A x : Set D) | a.val ∈ B x})
    (hno : ∀ x ∈ P.vars,
      NoProperBinaryAbsorber (restrictedOperation (hA x)) ∧ NoProperCenter (restrictedOperation (hA x)))
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    {x : X} (T : PropagationTree P x) (hx : x ∈ P.vars) (hne : ∃ a, T.Accepts B a) :
    IsPCSubuniverse (restrictedOperation (hA x)) {a : (A x : Set D) | T.Accepts B a.val} := by
  classical
  letI : Fintype T.Variables := Fintype.ofFinite _
  let V := fun v : T.Variables => (A (T.parent v) : Set D)
  letI : ∀ v : T.Variables, Fintype (V v) := fun _ => inferInstance
  let op := fun v : T.Variables => restrictedOperation (hA (T.parent v))
  let R : Set (∀ v : T.Variables, V v) :=
    {row | T.IsSolution A (fun v => (row v).val)}
  let C := fun v : T.Variables => {a : V v | a.val ∈ B (T.parent v)}
  have hR : IsSubuniverse (Relations.productOperation op) R := by
    intro rows hrows
    exact T.solution_relation_closed hA hconstraints (fun j v => (rows j v).val) hrows
  have hsub : IsSubdirectRelation R := by
    intro v a
    obtain ⟨φ, hφ, hφv⟩ := T.exists_assignment_at hs v a.val a.property
    refine ⟨fun q => ⟨φ q, hφ.respects_domains q⟩, hφ, Subtype.ext hφv⟩
  have hC : ∀ v, IsPCSubuniverse (op v) (C v) :=
    fun v => hB (T.parent v) (T.parent_mem_vars hx v)
  have hop : ∀ v, IsSpecialWeakNearUnanimity (op v) :=
    fun _ => restrictedOperation_isSpecialWeakNearUnanimity _ hw
  obtain ⟨φ₀, hφ₀⟩ := (T.has_solution_iff B).mpr hne
  let row₀ : ∀ v : T.Variables, V v :=
    fun v => ⟨φ₀ v, hBA (T.parent v) (hφ₀.respects_domains v)⟩
  have hrow₀ : row₀ ∈ R := hφ₀.change_domains (fun v => (row₀ v).property)
  have hrow₀C : ∀ v, row₀ v ∈ C v := fun v => hφ₀.respects_domains v
  have hprojectionNe : (restrictedCoordinateProjection C R T.rootVariable).Nonempty :=
    ⟨row₀ T.rootVariable, row₀, hrow₀, hrow₀C, rfl⟩
  have hrootNo := hno (T.parent T.rootVariable) (T.parent_mem_vars hx T.rootVariable)
  have hprojection := pc_nonempty_restricted_projection_isPC op hop C hC hR hsub T.rootVariable
    hrootNo.1 hrootNo.2 hprojectionNe
  have heq : restrictedCoordinateProjection C R T.rootVariable =
      {a : (A (T.parent T.rootVariable) : Set D) | T.Accepts B a.val} := by
    ext a
    constructor
    · rintro ⟨row, hrow, hrowC, hroot⟩
      exact (T.accepts_iff_exists_assignment B a.val).mpr
        ⟨fun v => (row v).val, hrow.change_domains hrowC, congrArg Subtype.val hroot⟩
    · intro ha
      obtain ⟨φ, hφ, hφroot⟩ := (T.accepts_iff_exists_assignment B a.val).mp ha
      let row : ∀ v : T.Variables, V v :=
        fun v => ⟨φ v, hBA (T.parent v) (hφ.respects_domains v)⟩
      exact ⟨row, hφ.change_domains (fun v => (row v).property),
        fun v => hφ.respects_domains v, Subtype.ext hφroot⟩
  rw [heq] at hprojection
  change IsPCSubuniverse (restrictedOperation (hA (T.parent T.rootVariable)))
    {a : (A (T.parent T.rootVariable) : Set D) | T.Accepts B a.val} at hprojection
  rw [T.parent_rootVariable] at hprojection
  exact hprojection

end ImpDichotomy.CSP.ScopedInstance.PropagationTree
