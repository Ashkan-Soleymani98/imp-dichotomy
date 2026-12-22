import ImpDichotomy.CSP.DirectFreeConjunction

/-!
# Actual free-boundary substitution with fresh internal variables

A concrete finite copied instance is renamed onto new boundary names and
an independent copy of each original internal variable.  Its projected
relation is exactly the preimage under the displayed boundary substitution.
Parent maps and individual constraints remain explicit.
-/

namespace ImpDichotomy.CSP.OrbitCover

variable {D Y I F : Type} {Γ : Language D} {P₀ : Instance Γ Y} {boundary : I → Y}

namespace BoundarySubstitution

abbrev Internal (C : Presentation P₀ boundary) := {x : C.carrier // x ∉ Set.range C.free}
abbrev Variable (C : Presentation P₀ boundary) (F : Type) := F ⊕ Internal C

instance finiteVariable [Finite F] (C : Presentation P₀ boundary) : Finite (Variable C F) := by
  letI : Finite C.carrier := C.finite
  infer_instance

def parent (C : Presentation P₀ boundary) (newParent : F → Y) : Variable C F → Y
  | .inl i => newParent i
  | .inr x => C.parent x.val

noncomputable def copyVariable (C : Presentation P₀ boundary) (f : I → F) (x : C.carrier) :
    Variable C F := by
  classical
  exact if hx : ∃ i, C.free i = x then .inl (f (Classical.choose hx)) else .inr ⟨x, hx⟩

@[simp] theorem parent_copyVariable (C : Presentation P₀ boundary) (f : I → F) (newParent : F → Y)
    (hparent : ∀ i, newParent (f i) = boundary i) (x : C.carrier) :
    parent C newParent (copyVariable C f x) = C.parent x := by
  classical
  unfold copyVariable
  split_ifs with hx
  · change newParent (f (Classical.choose hx)) = C.parent x
    exact (hparent _).trans ((C.parent_free _).symm.trans (congrArg C.parent (Classical.choose_spec hx)))
  · rfl

@[simp] theorem copyVariable_free (C : Presentation P₀ boundary) (hfree : Function.Injective C.free)
    (f : I → F) (i : I) : copyVariable C f (C.free i) = .inl (f i) := by
  classical
  have hx : ∃ q, C.free q = C.free i := ⟨i, rfl⟩
  rw [copyVariable, dif_pos hx, hfree (Classical.choose_spec hx)]

noncomputable def presentation [Finite F] (C : Presentation P₀ boundary) (f : I → F)
    (newParent : F → Y) (hparent : ∀ i, newParent (f i) = boundary i) :
    Presentation P₀ newParent where
  carrier := Variable C F
  finite := inferInstance
  problem := C.problem.renameVariables (copyVariable C f)
  parent := parent C newParent
  free := Sum.inl
  parent_free := fun _ => rfl
  constraint_parent := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have heq : (c₀.renameVariables (copyVariable C f)).renameVariables (parent C newParent) =
        c₀.renameVariables C.parent := by
      cases c₀ with
      | mk symbol scope =>
          simp only [Constraint.renameVariables, Function.comp_def, parent_copyVariable C f newParent hparent]
    exact (Eq.to_iff (congrArg (fun c => c ∈ P₀.constraints) heq)).mpr (C.constraint_parent c₀ hc₀)

def pullValues (domains : Domains Y D) (f : I → F) (newParent : F → Y)
    (hparent : ∀ i, newParent (f i) = boundary i) (a : ∀ q, ↥(domains (newParent q))) :
    ∀ i, ↥(domains (boundary i)) := fun i =>
  ⟨(a (f i)).val, by rw [← hparent i]; exact (a (f i)).property⟩

/-- The two directions explicitly extend/restrict actual assignments,
including unused original internal variables and new boundary names. -/
theorem presentation_relation [Finite F] (C : Presentation P₀ boundary)
    (hfree : Function.Injective C.free) (f : I → F) (newParent : F → Y)
    (hparent : ∀ i, newParent (f i) = boundary i) (domains : Domains Y D) :
    (presentation C f newParent hparent).relation domains =
      {a | pullValues domains f newParent hparent a ∈ C.relation domains} := by
  classical
  ext a
  constructor
  · rintro ⟨ψ, hψ, hdom, hboundary⟩
    refine ⟨ψ ∘ copyVariable C f, ?_, ?_, ?_⟩
    · intro c hc
      exact hψ (c.renameVariables (copyVariable C f)) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · intro x
      have h := hdom (copyVariable C f x)
      simpa only [Function.comp_apply, presentation, parent_copyVariable C f newParent hparent] using h
    · intro i
      simpa only [Function.comp_apply, copyVariable_free C hfree, pullValues] using hboundary (f i)
  · rintro ⟨φ, hφsol, hφdom, hφfree⟩
    let ψ : Variable C F → D
      | .inl q => (a q).val
      | .inr x => φ x.val
    have hcopy : ψ ∘ copyVariable C f = φ := by
      funext x
      change ψ (copyVariable C f x) = φ x
      unfold copyVariable
      split_ifs with hx
      · exact (hφfree _).symm.trans (congrArg φ (Classical.choose_spec hx))
      · rfl
    refine ⟨ψ, ?_, ?_, fun _ => rfl⟩
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have h := hφsol c₀ hc₀
      change c₀.Satisfied (ψ ∘ copyVariable C f)
      rwa [hcopy]
    · intro x
      cases x with
      | inl q => exact (a q).property
      | inr x => exact hφdom x.val

@[simp] theorem constraints_length [Finite F] (C : Presentation P₀ boundary) (f : I → F)
    (newParent : F → Y) (hparent : ∀ i, newParent (f i) = boundary i) :
    (presentation C f newParent hparent).problem.constraints.length = C.problem.constraints.length := by
  simp only [presentation, Instance.renameVariables, List.length_map]

end BoundarySubstitution
end ImpDichotomy.CSP.OrbitCover
