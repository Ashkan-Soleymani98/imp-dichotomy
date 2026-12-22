import ImpDichotomy.CSP.RestrictedValueTableStability
import ImpDichotomy.CSP.NativeCopiedCoverDomains

/-!
# Occurrence stability through actual named copied-cover tables

Both numbering and parent maps are used explicitly.  No preservation of
stability is supplied as a coding assumption: every copied clause has an
actual parent clause with the same relation symbol and argument index.
-/

namespace ImpDichotomy.CSP.Heterogeneous.System

open Relations

variable {X D : Type} [Fintype D] {E : X → Finset D} {m : ℕ}

theorem named_scope_injective (P : System X (fun x => (E x : Set D)) m)
    (hP : ∀ j, Function.Injective (P.constraint j).scope) :
    ∀ c ∈ P.namedInstance.constraints, Function.Injective c.scope := by
  intro c hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  exact (hP j).comp (P.constraint j).argumentNumbers.symm.injective

theorem named_occurrence_stable
    (P : System X (fun x => (E x : Set D)) m) [∀ j, DecidableEq (P.constraint j).Index]
    (x : X) (σ : Set (↥(E x : Set D) × ↥(E x : Set D)))
    (hP : ∀ j, ∀ q : (P.constraint j).Index, ∀ e : (P.constraint j).scope q=x,
      StableAt (P.constraint j).relation q
        {p | (castValue (A := fun x => (E x : Set D)) e p.1,
          castValue (A := fun x => (E x : Set D)) e p.2) ∈ σ})
    (c : ImpDichotomy.Constraint P.namedLanguage X) (hc : c ∈ P.namedInstance.constraints)
    (q : Fin (P.namedLanguage.arity c.symbol)) (e : c.scope q=x) :
    StableAt {t | t ∈ P.namedLanguage.table c.symbol} q (subtypeValuePairs σ) := by
  classical
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  change (P.constraint j).scope ((P.constraint j).argumentNumbers.symm q)=x at e
  have h := (P.constraint j).valueTable_stableAt q
    {p | (castValue (A := fun x => (E x : Set D)) e p.1,
      castValue (A := fun x => (E x : Set D)) e p.2) ∈ σ}
    (hP j _ e)
  rw [subtypeValuePairs_castValue (E := fun x => (E x : Set D)) e σ] at h
  exact h

end ImpDichotomy.CSP.Heterogeneous.System

namespace ImpDichotomy.CSP.OrbitCover.Presentation

open Relations Heterogeneous

variable {D X I : Type} {Γ : Language D} {P : Instance Γ X} {boundary : I → X}

local instance domainSystemIndexDecidableEq (C : Presentation P boundary) (domains : Domains X D)
    (j : Fin C.problem.constraints.length) : DecidableEq ((C.domainSystem domains).constraint j).Index :=
  inferInstanceAs (DecidableEq (Fin (Γ.arity (C.problem.constraints.get j).symbol)))

theorem copied_scope_injective (C : Presentation P boundary)
    (hP : ∀ c ∈ P.constraints, Function.Injective c.scope) :
    ∀ c ∈ C.problem.constraints, Function.Injective c.scope := by
  intro c hc q q' h
  apply hP (c.renameVariables C.parent) (C.constraint_parent c hc)
  exact congrArg C.parent h

theorem domainSystem_scope_injective (C : Presentation P boundary) (domains : Domains X D)
    (hP : ∀ c ∈ P.constraints, Function.Injective c.scope) :
    ∀ j, Function.Injective ((C.domainSystem domains).constraint j).scope :=
  fun j => C.copied_scope_injective hP (C.problem.constraints.get j) (List.get_mem _ j)

theorem copied_raw_occurrence_stable (C : Presentation P boundary) (i : I) (σ : Set (D×D))
    (hP : ∀ c ∈ P.constraints, ∀ q, c.scope q=boundary i →
      StableAt {t | t ∈ Γ.table c.symbol} q σ)
    (c : ImpDichotomy.Constraint Γ C.carrier) (hc : c ∈ C.problem.constraints)
    (q : Fin (Γ.arity c.symbol)) (e : c.scope q=C.free i) :
    StableAt {t | t ∈ Γ.table c.symbol} q σ := by
  exact hP (c.renameVariables C.parent) (C.constraint_parent c hc) q
    ((congrArg C.parent e).trans (C.parent_free i))

theorem domainSystem_occurrence_stable (C : Presentation P boundary) (domains : Domains X D)
    (i : I) (σ : Set (↥(domains (boundary i) : Set D) × ↥(domains (boundary i) : Set D)))
    (hP : ∀ c ∈ P.constraints, ∀ q, c.scope q=boundary i →
      StableAt {t | t ∈ Γ.table c.symbol} q (subtypeValuePairs σ))
    (j : Fin C.problem.constraints.length)
    (q : ((C.domainSystem domains).constraint j).Index)
    (e : ((C.domainSystem domains).constraint j).scope q=C.free i) :
    StableAt ((C.domainSystem domains).constraint j).relation q
      {p | (castValue (A := fun x => (domains x : Set D))
          ((congrArg C.parent e).trans (C.parent_free i)) p.1,
        castValue (A := fun x => (domains x : Set D))
          ((congrArg C.parent e).trans (C.parent_free i)) p.2) ∈ σ} := by
  let c := C.problem.constraints.get j
  letI : DecidableEq c.toHeterogeneous.Index :=
    inferInstanceAs (DecidableEq (Fin (Γ.arity c.symbol)))
  have hraw := C.copied_raw_occurrence_stable i (subtypeValuePairs σ) hP c (List.get_mem _ j) q e
  apply Constraint.restrictDomains_stableAt_valuePairs (c.toHeterogeneous)
    (fun z => (domains (C.parent z) : Set D)) q
    {p | (castValue (A := fun x => (domains x : Set D))
        ((congrArg C.parent e).trans (C.parent_free i)) p.1,
      castValue (A := fun x => (domains x : Set D))
        ((congrArg C.parent e).trans (C.parent_free i)) p.2) ∈ σ}
  rw [subtypeValuePairs_castValue (E := fun x => (domains x : Set D)) _ σ]
  exact hraw

end ImpDichotomy.CSP.OrbitCover.Presentation
