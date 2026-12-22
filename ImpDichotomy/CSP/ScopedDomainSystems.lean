import ImpDichotomy.CSP.ReductionStrategy
import ImpDichotomy.CSP.CrucialReplacementSolutions

/-!
# Scoped instances on their actual finite domain carriers

The native variable type is the literal occurring-variable subtype.
Each constraint keeps its actual finite physical scope and raw table,
with values typed in the supplied closed domain. Domain restrictions and
solutions agree exactly with the existing scoped semantics; no values on
unused ambient variables and no extra unary constraints are introduced.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}

def domainConstraint (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (j : Fin P.constraints.length) :
    Heterogeneous.Constraint P.vars (fun x => (A.domains x.val : Set D)) where
  Index := (P.constraints.get j).scope
  enumeration := inferInstance
  scope x := ⟨x.val, P.scopes_subset _ (List.get_mem _ _) x.property⟩
  relation := {a | (fun x => (a x).val) ∈ (P.constraints.get j).table}

def domainSystem (P : ScopedInstance X D) (A : ClosedDomains (X := X) w) :
    Heterogeneous.System P.vars (fun x => (A.domains x.val : Set D)) P.constraints.length :=
  ⟨P.domainConstraint A⟩

def domainOperations (P : ScopedInstance X D) (A : ClosedDomains (X := X) w) :=
  fun x : P.vars => A.operation x.val

instance domainSystem_indexDecidableEq (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (j : Fin P.constraints.length) : DecidableEq ((P.domainSystem A).constraint j).Index :=
  inferInstanceAs (DecidableEq (P.constraints.get j).scope)

theorem domainSystem_scope_injective (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (j : Fin P.constraints.length) : Function.Injective ((P.domainSystem A).constraint j).scope := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x : P.vars => x.val) hab

theorem domainSystem_compatible (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (hconstraints : ∀ c ∈ P.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D))) :
    ∀ j, ((P.domainSystem A).constraint j).Compatible (P.domainOperations A) := by
  intro j args hargs
  exact hconstraints _ (List.get_mem _ _) (fun q x => (args q x).val) hargs

theorem domainSystem_constraints_iff (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (a : ∀ x : P.vars, (A.domains x.val : Set D)) :
    a ∈ (P.domainSystem A).Solutions ↔
      ∀ c (hc : c ∈ P.constraints), P.Satisfies (fun x => (a x).val) c hc := by
  constructor
  · intro ha c hc
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
    subst c
    exact ha j
  · intro ha j
    exact ha _ (List.get_mem _ _)

theorem domainSystem_solutions_iff (P : ScopedInstance X D) (A : ClosedDomains (X := X) w)
    (a : ∀ x : P.vars, (A.domains x.val : Set D)) :
    a ∈ (P.domainSystem A).Solutions ↔
      (fun x => (a x).val) ∈ (P.withDomains A.domains).Solutions := by
  rw [P.domainSystem_constraints_iff A a]
  constructor
  · exact fun ha => ⟨fun x => (a x).property, ha⟩
  · exact fun ha => ha.2

theorem domainSystem_restrictedSolutions_iff (P : ScopedInstance X D)
    (A B : ClosedDomains (X := X) w) (a : ∀ x : P.vars, (A.domains x.val : Set D)) :
    a ∈ (P.domainSystem A).restrictedSolutions (fun x => A.relative B x.val) ↔
      (fun x => (a x).val) ∈ (P.withDomains B.domains).Solutions := by
  change (a ∈ (P.domainSystem A).Solutions ∧ ∀ x, (a x).val ∈ B.domains x.val) ↔ _
  rw [P.domainSystem_constraints_iff A a]
  exact ⟨fun ha => ⟨ha.2, ha.1⟩, fun ha => ⟨ha.2, ha.1⟩⟩

end ImpDichotomy.CSP.ScopedInstance
