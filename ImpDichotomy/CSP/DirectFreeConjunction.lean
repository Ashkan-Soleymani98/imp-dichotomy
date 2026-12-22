import ImpDichotomy.CSP.KeyCoverConjunction

/-!
# Copied-cover conjunctions with directly verified free-variable injectivity

The designated parent names may coincide.  Injectivity of each actual
free-variable embedding is sufficient for the same concrete fresh-variable
conjunction semantics; no injectivity of the parent-boundary map is needed.
This permits the two boundary copies in the source 9.9 gadget.
-/

namespace ImpDichotomy.CSP.OrbitCover.FiniteFamily

variable {D Y I J : Type} {Γ : Language D} {P₀ : Instance Γ Y} {boundary : I → Y}

@[simp] theorem copyVariable_free_of_injective (C : J → Presentation P₀ boundary)
    (hfree : ∀ j, Function.Injective (C j).free) (j : J) (i : I) :
    copyVariable C j ((C j).free i) = .inl i := by
  classical
  have hx : ∃ q, (C j).free q = (C j).free i := ⟨i, rfl⟩
  rw [copyVariable, dif_pos hx]
  congr 1
  exact hfree j (Classical.choose_spec hx)

theorem presentation_relation_of_free_injective [Finite I] [Fintype J]
    (C : J → Presentation P₀ boundary) (hfree : ∀ j, Function.Injective (C j).free)
    (domains : Domains Y D) :
    (presentation C).relation domains = {a | ∀ j, a ∈ (C j).relation domains} := by
  classical
  ext a
  constructor
  · rintro ⟨ψ, hψ, hdom, hboundary⟩
    intro j
    refine ⟨ψ ∘ copyVariable C j, (problem_solutions_iff C ψ).mp hψ j, ?_, ?_⟩
    · intro x
      have h := hdom (copyVariable C j x)
      simpa only [Function.comp_apply, presentation, parent_copyVariable] using h
    · intro i
      simpa only [Function.comp_apply, copyVariable_free_of_injective C hfree] using hboundary i
  · intro ha
    have hwitness (j : J) : ∃ φ : (C j).carrier → D,
        φ ∈ (C j).problem.Solutions ∧ Respects (domains ∘ (C j).parent) φ ∧
          ∀ i, φ ((C j).free i) = (a i).val := ha j
    choose φ hφsol hφdom hφfree using hwitness
    let ψ : Variable C → D
      | .inl i => (a i).val
      | .inr x => φ x.1 x.2.val
    have hcopy (j : J) : ψ ∘ copyVariable C j = φ j := by
      funext x
      change ψ (copyVariable C j x) = φ j x
      unfold copyVariable
      split_ifs with hx
      · change (a (Classical.choose hx)).val = φ j x
        exact (hφfree j _).symm.trans (congrArg (φ j) (Classical.choose_spec hx))
      · rfl
    refine ⟨ψ, ?_, ?_, fun _ => rfl⟩
    · apply (problem_solutions_iff C ψ).mpr
      intro j
      rw [hcopy]
      exact hφsol j
    · intro x
      cases x with
      | inl i => exact (a i).property
      | inr x => exact hφdom x.1 x.2.val

end ImpDichotomy.CSP.OrbitCover.FiniteFamily
