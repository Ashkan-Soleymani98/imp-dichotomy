import ImpDichotomy.CSP.NativeCoordinateStability
import ImpDichotomy.Reduction.Canonical

/-!
# Named finite-language instances as actual heterogeneous systems

The constructor retains every list entry, finite argument index, scope
and table.  Solutions, restricted solutions, preservation and scope
injectivity transfer exactly, including repeats, nullaries and unused
variables.  This connects the actual copied pp presentations to the
native reduction lemmas without a semantic-correctness premise.
-/

namespace ImpDichotomy

open Algebra CSP.Heterogeneous

variable {D X : Type} {Γ : Language D} {k : ℕ}

def Constraint.toHeterogeneous (c : Constraint Γ X) : CSP.Heterogeneous.Constraint X (fun _ => D) where
  Index := Fin (Γ.arity c.symbol)
  enumeration := inferInstance
  scope := c.scope
  relation := {a | a ∈ Γ.table c.symbol}

def Instance.toHeterogeneous (P : Instance Γ X) : CSP.Heterogeneous.System X (fun _ => D) P.constraints.length where
  constraint := fun j => (P.constraints.get j).toHeterogeneous

instance (P : Instance Γ X) (j : Fin P.constraints.length) :
    DecidableEq ((P.toHeterogeneous).constraint j).Index :=
  inferInstanceAs (DecidableEq (Fin (Γ.arity (P.constraints.get j).symbol)))

theorem Instance.toHeterogeneous_solutions (P : Instance Γ X) : P.toHeterogeneous.Solutions = P.Solutions := by
  ext a
  constructor
  · intro ha c hc
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
    subst c
    exact ha j
  · intro ha j
    exact ha (P.constraints.get j) (List.get_mem _ _)

theorem Instance.toHeterogeneous_compatible (P : Instance Γ X) {w : (Fin k → D) → D}
    (hw : Preserves Γ w) : ∀ j, ((P.toHeterogeneous).constraint j).Compatible (fun _ => w) := by
  intro j a ha
  exact hw (P.constraints.get j).symbol a ha

theorem Instance.toHeterogeneous_scope_injective (P : Instance Γ X)
    (hP : ∀ c ∈ P.constraints, Function.Injective c.scope) :
    ∀ j, Function.Injective ((P.toHeterogeneous).constraint j).scope :=
  fun j => hP (P.constraints.get j) (List.get_mem _ _)

theorem Instance.toHeterogeneous_restrictedSolutions (P : Instance Γ X) (domains : CSP.Domains X D) :
    P.toHeterogeneous.restrictedSolutions (fun x => (domains x : Set D)) =
      {a | a ∈ P.Solutions ∧ CSP.Respects domains a} := by
  ext a
  change (a ∈ P.toHeterogeneous.Solutions ∧ ∀ x, a x ∈ domains x) ↔ _
  rw [P.toHeterogeneous_solutions]
  rfl

theorem Instance.solutions_subuniverse {P : Instance Γ X} {w : (Fin k → D) → D} (hw : Preserves Γ w) :
    IsSubuniverse (CSP.Relations.productOperation (fun _ : X => w)) P.Solutions := by
  rw [← P.toHeterogeneous_solutions]
  exact CSP.Heterogeneous.System.solutions_closed (P.toHeterogeneous_compatible hw)

end ImpDichotomy
