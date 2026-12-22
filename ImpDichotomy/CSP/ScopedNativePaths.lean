import ImpDichotomy.CSP.ScopedDomainConsistency
import ImpDichotomy.CSP.ScopedConstraintLinks
import ImpDichotomy.CSP.ScopedCyclePaths

/-!
# Actual path-cycle consistency from scoped to native domain systems

Each native step is sent to the concrete coded link of its original
physical scope. A coded supporting row reflects to an actual typed native
row. Concatenation reflects its actual intermediate domain value. Thus
scoped cycle consistency proves native cycle consistency without a path
realization or cycle-consistency transport premise.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}
    {P : ScopedInstance (Fin n) D}

def nativePathToCoded (P : ScopedInstance (Fin n) D) (A : ClosedDomains (X := Fin n) w) :
    {x y : P.vars} → Heterogeneous.ConstraintPath (P.domainSystem A) x y →
      CSP.ConstraintPath (P.withDomains A.domains).codedInstance x y
  | _, _, .nil x => .nil x
  | _, _, .transport h => by cases h; exact .nil _
  | _, _, .step j i i' =>
      .cons ((P.withDomains A.domains).codedScopeLink j i i') (.nil _)
  | _, _, .append p q => (P.nativePathToCoded A p).append (P.nativePathToCoded A q)

theorem nativeStep_supports_of_coded (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) (j : Fin P.constraints.length)
    (i i' : ((P.domainSystem A).constraint j).Index)
    (a : (A.domains (((P.domainSystem A).constraint j).scope i).val : Set D))
    (b : (A.domains (((P.domainSystem A).constraint j).scope i').val : Set D))
    (h : ((P.withDomains A.domains).codedScopeLink j i i').Supports
      (P.withDomains A.domains).codedDomains a.val b.val) :
    (Heterogeneous.ConstraintPath.step (P := P.domainSystem A) j i i').Supports a b := by
  have hrow := ((P.withDomains A.domains).codedScopeLink_supports_iff j i i' a.val b.val).mp h
  obtain ⟨f, hf, hdom, hfi, hfi'⟩ := (ScopedConstraint.mem_binaryProjection _ A.domains i i' _ _).mp hrow
  let t : ∀ q : ((P.domainSystem A).constraint j).Index,
      (A.domains (((P.domainSystem A).constraint j).scope q).val : Set D) :=
    fun q => ⟨f q, hdom q⟩
  exact ⟨t, hf, ((P.domainSystem A).constraint j).coherentTuple_of_scope_injective
    (P.domainSystem_scope_injective A j) t, Subtype.ext hfi, Subtype.ext hfi'⟩

theorem nativePath_supports_of_coded (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) {x y : P.vars}
    (path : Heterogeneous.ConstraintPath (P.domainSystem A) x y)
    (a : (A.domains x.val : Set D)) (b : (A.domains y.val : Set D))
    (h : (P.nativePathToCoded A path).Supports (P.withDomains A.domains).codedDomains a.val b.val) :
    path.Supports a b := by
  induction path with
  | nil => exact Subtype.ext h.1
  | transport e =>
      cases e
      exact Subtype.ext h.1
  | step j i i' =>
      obtain ⟨c, hac, hcb⟩ := h
      exact P.nativeStep_supports_of_coded A j i i' a b (hcb.1 ▸ hac)
  | @append x y z p q ihp ihq =>
      obtain ⟨c, hac, hcb⟩ := ((P.nativePathToCoded A p).supports_append_iff
        (P.nativePathToCoded A q) a.val b.val).mp h
      let c' : (A.domains y.val : Set D) := ⟨c, hac.endpoints.2⟩
      exact ⟨c', ihp a c' hac, ihq c' b hcb⟩

theorem domainSystem_pathCycle (P : ScopedInstance (Fin n) D)
    (A : ClosedDomains (X := Fin n) w) (hcycle : (P.withDomains A.domains).IsCycleConsistent) :
    (P.domainSystem A).IsPathCycleConsistent := by
  intro x a path
  exact P.nativePath_supports_of_coded A path a a
    (hcycle.2 x a.val a.property (P.nativePathToCoded A path))

end ImpDichotomy.CSP.ScopedInstance
