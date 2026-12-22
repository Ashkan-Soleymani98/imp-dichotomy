import ImpDichotomy.Complexity.CoreBitLanguage
import ImpDichotomy.Complexity.NegativeDichotomy
import ImpDichotomy.Reduction.SelectedImageCore

/-!
# Lemma 5.4. Hardness with restricted singleton pins

The named values enumerate the pin set, with repetitions allowed. An
endomorphism of the expanded language fixes all these values. Its core
retraction therefore retains them, and the original and restricted binary
satisfiability languages agree on all words.
-/

namespace ImpDichotomy.Complexity.RestrictedSingletonHardness

open Algorithm.NumberedConstants Reduction

variable {D : Type} [Fintype D] [Nonempty D] {b : ℕ}

/-- If no Taylor subdomain contains all named values, the CSP with just
those additional singleton relations is NP-complete. -/
theorem restricted_singletons_npComplete (Γ : Language D) (values : Fin b → D)
    (h : ¬ ∃ A : Finset D, IsTaylorSubdomain Γ A ∧ Set.range values ⊆ (A : Set D)) :
    NPComplete (CSPBinary.satisfiabilityLanguage (language Γ values)) := by
  classical
  obtain ⟨A, hA, r, hrange, _, hcore⟩ := exists_core_retraction (language Γ values)
  have hfix := ((SelectedImageCore.endomorphism_language_iff Γ values r.val).mp r.property).2
  have hpins : Set.range values ⊆ (A : Set D) := by
    rintro _ ⟨i, rfl⟩
    exact hfix i ▸ hrange (values i)
  have hnot : ¬HasTaylor ((language Γ values).induced A) := by
    intro ht
    exact h ⟨A, ⟨hA, SelectedImageCore.hasTaylor_original_induced Γ values A ht⟩, hpins⟩
  obtain ⟨a, ha⟩ := hA
  letI : Nonempty A := ⟨⟨a, ha⟩⟩
  rw [CSPCoreBinary.satisfiabilityLanguage_eq A r hrange]
  exact NegativeDichotomy.core_satisfiability_npComplete _ (Fintype.equivFin A) hcore hnot

/-- In particular, naming the image of any noncovered endomorphism suffices. -/
theorem noncovered_image_npComplete (Γ : Language D) (e : endomorphisms Γ)
    (he : ¬Covered Γ e) (values : Fin b → D) (hrange : Set.range values = Set.range e.val) :
    NPComplete (CSPBinary.satisfiabilityLanguage (language Γ values)) := by
  apply restricted_singletons_npComplete
  rintro ⟨A, hA, hvalues⟩
  rw [hrange] at hvalues
  exact he ⟨A, hA, fun a => hvalues ⟨a, rfl⟩⟩

end ImpDichotomy.Complexity.RestrictedSingletonHardness
