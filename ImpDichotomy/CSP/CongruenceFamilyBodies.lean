import ImpDichotomy.CSP.CongruenceCopyStability
import ImpDichotomy.CSP.ParentedGluedAlgebras

/-! # The literal congruence-cover bodies in the source 9.11 conjunction -/

namespace ImpDichotomy.CSP.OrbitCover.Presentation

open Heterogeneous

variable {D Y I : Type} {Γ : Language D} {P : Instance Γ Y} {boundary : I → Y}

theorem native_scopes_injective (C : Presentation P boundary)
    (hP : ∀ c∈P.constraints,Function.Injective c.scope) :
    ∀ j,Function.Injective (C.problem.toHeterogeneous.constraint j).scope := by
  apply C.problem.toHeterogeneous_scope_injective
  intro c hc i i' hii
  have hp := hP (c.renameVariables C.parent) (C.constraint_parent c hc)
  exact hp (congrArg C.parent hii)

end ImpDichotomy.CSP.OrbitCover.Presentation

namespace ImpDichotomy.CSP.CongruenceMerge

open Algebra Relations OrbitCover Heterogeneous

variable {X Z J : Type} {A : X → Type} {x : X} [Fintype (A x)]
    {k : ℕ} {w : (Fin k → A x) → A x}
    (c d e : OperationCongruence w)

theorem template_scope_injective :
    ∀ q∈(problem c d e).constraints,Function.Injective q.scope := by
  intro q hq
  change q∈[atom c d e 0,atom c d e 1,atom c d e 2] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · change Function.Injective (scope 0)
    decide
  rcases List.mem_cons.mp hq with rfl | hq
  · change Function.Injective (scope 1)
    decide
  have hq' : q=atom c d e 2 := List.mem_singleton.mp hq
  subst q
  change Function.Injective (scope 2)
  decide

noncomputable def familyBody
    (p : Z → X) (shared : Fin 2 → Z) (hshared : ∀ i,p (shared i)=x)
    (C : Presentation (problem c d e) boundary) :
    FreeSystemGluing.Parented.Body A p shared where
  Variables := C.carrier
  finite := by
    letI := C.finite
    exact Fintype.ofFinite C.carrier
  parent := fun _ => x
  count := C.problem.constraints.length
  system := C.problem.toHeterogeneous
  free := C.free
  free_injective := copied_free_injective c d e C
  parent_free := fun i => (hshared i).symm

theorem familyBody_expanded {m : ℕ} (P : System X A m)
    (p : Z → X) (shared : Fin 2 → Z) (hshared : ∀ i,p (shared i)=x)
    (C : Presentation (problem c d e) boundary) :
    ExpandedCovering P (familyBody c d e p shared hshared C).parent
      (familyBody c d e p shared hshared C).system := by
  constructor
  intro j
  right
  refine ⟨fun _ _ => rfl,?_⟩
  intro a
  have hsol : (fun _ : C.carrier => a x)∈C.problem.toHeterogeneous.Solutions := by
    rw [C.problem.toHeterogeneous_solutions]
    exact copied_constant_solution c d e C (a x)
  exact hsol j

theorem familyBody_scope_injective
    (p : Z → X) (shared : Fin 2 → Z) (hshared : ∀ i,p (shared i)=x)
    (C : Presentation (problem c d e) boundary) :
    ∀ j,Function.Injective ((familyBody c d e p shared hshared C).system.constraint j).scope :=
  C.native_scopes_injective (template_scope_injective c d e)

theorem familyBody_preserved
    (p : Z → X) (shared : Fin 2 → Z) (hshared : ∀ i,p (shared i)=x)
    (C : Presentation (problem c d e) boundary) :
    (familyBody c d e p shared hshared C).system.PreservedBy (fun _ => w) :=
  C.problem.toHeterogeneous_compatible (preserves c d e)

end ImpDichotomy.CSP.CongruenceMerge
