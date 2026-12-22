import ImpDichotomy.CSP.NativeTableStability
import ImpDichotomy.CSP.RestrictedBoundaryLifts

/-! # Stability of literal domain-restricted tables and pair casts -/

namespace ImpDichotomy.CSP.Heterogeneous

open Relations

variable {X D : Type}

theorem subtypeValuePairs_castValue {E : X → Set D} {x y : X} (e : x=y)
    (σ : Set (E y × E y)) :
    subtypeValuePairs {p : E x × E x |
      (castValue (A := fun x => E x) e p.1,castValue (A := fun x => E x) e p.2) ∈ σ} =
      subtypeValuePairs σ := by
  cases e
  rfl

theorem Constraint.restrictDomains_stableAt_valuePairs (c : Constraint X (fun _ => D))
    [DecidableEq c.Index] (E : X → Set D) (i : c.Index)
    (σ : Set (E (c.scope i) × E (c.scope i)))
    (hσ : StableAt c.relation i (subtypeValuePairs σ)) :
    StableAt (c.restrictDomains E).relation i σ := by
  intro a ha b hab
  change (fun q => (Function.update a i b q).val) ∈ c.relation
  have heq : (fun q => (Function.update a i b q).val) =
      Function.update (fun q => (a q).val) i b.val :=
    domainValues_update (fun q => E (c.scope q)) a i b
  rw [heq]
  exact hσ _ ha b.val ⟨(a i,b),hab,rfl⟩

end ImpDichotomy.CSP.Heterogeneous
