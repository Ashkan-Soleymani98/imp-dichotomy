import ImpDichotomy.CSP.NativeDomainRestrictions
import ImpDichotomy.CSP.ConstraintTupleExtensions

/-! # Actual coherent-domain tuple extensions for normalized native scopes -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X → Type}

theorem castValue_mem_domains (D : ∀ x, Set (A x)) {x y : X} (h : x = y)
    (a : A x) (ha : a ∈ D x) : castValue h a ∈ D y := by cases h; exact ha

theorem Constraint.exists_assignment_realizing_in_domains
    (c : Constraint X A) (hinj : Function.Injective c.scope)
    (D : ∀ x, Set (A x)) (hD : ∀ x, (D x).Nonempty)
    (t : ∀ i, A (c.scope i)) (htD : ∀ i, t i ∈ D (c.scope i)) :
    ∃ a : ∀ x, A x, (∀ x, a x ∈ D x) ∧ ∀ i, a (c.scope i) = t i := by
  classical
  letI (x : X) : Nonempty (D x) := ⟨⟨Classical.choose (hD x), Classical.choose_spec (hD x)⟩⟩
  let t' : ∀ i, D (c.scope i) := fun i => ⟨t i, htD i⟩
  obtain ⟨a, ha⟩ := (c.restrictDomains D).exists_assignment_realizing hinj t'
  exact ⟨fun x => (a x).val, fun x => (a x).property, fun i => congrArg Subtype.val (ha i)⟩

end ImpDichotomy.CSP.Heterogeneous
