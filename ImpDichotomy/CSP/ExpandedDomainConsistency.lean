import ImpDichotomy.CSP.NativeDomainExtensions
import ImpDichotomy.CSP.ActualExpandedCycles

/-!
# Actual expanded coverings retain current-domain one-consistency

A weakened copied row is obtained by extending an actual supporting row
of its source constraint inside the current domains. Reflexive copied
constraints use an actual current-domain assignment with the requested
value. All tuple extensions and default values are constructed from the
displayed nonempty-domain hypotheses.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y : Type} {A : X → Type} {m l : ℕ} {P : System X A m}
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}

theorem ExpandedCovering.oneConsistentOn (hcover : ExpandedCovering P parent Q)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ x, Set (A x)) (hD : ∀ x, (D x).Nonempty)
    (hP : P.IsOneConsistentOn D) : Q.IsOneConsistentOn (fun y => D (parent y)) := by
  classical
  have hrow (j : Fin l) (g : ∀ x, A x) (hg : ∀ x, g x ∈ D x)
      (hgood : ((Q.constraint j).pushForward parent).Satisfies g)
      (i : (Q.constraint j).Index) (b : A (parent ((Q.constraint j).scope i)))
      (hgb : g (parent ((Q.constraint j).scope i)) = b) :
      ∃ t ∈ (Q.constraint j).relation, (Q.constraint j).CoherentTuple t ∧
        (∀ q, t q ∈ D (parent ((Q.constraint j).scope q))) ∧ t i = b := by
    refine ⟨fun q => g (parent ((Q.constraint j).scope q)), hgood, ?_,
      fun q => hg _, hgb⟩
    intro q q' e
    have h := castValue_assignment (congrArg parent e) g
    rw [castValue_comp parent e] at h
    exact h
  intro j i b hb
  rcases hcover.constraint j with ⟨_, source, hweak⟩ | ⟨_, href⟩
  · obtain ⟨u, hu⟩ := hweak.1 ⟨i, rfl⟩
    obtain ⟨t, ht, _, htD, htu⟩ := hP source u (castValue hu.symm b)
      (castValue_mem_domains D hu.symm b hb)
    obtain ⟨g, hgD, hgt⟩ := (P.constraint source).exists_assignment_realizing_in_domains
      (hinj source) D hD t htD
    have hgSource : (P.constraint source).Satisfies g := by
      change (fun q => g ((P.constraint source).scope q)) ∈ (P.constraint source).relation
      rwa [funext hgt]
    have hgb : g (parent ((Q.constraint j).scope i)) = b := by
      have h := castValue_assignment hu g
      rw [hgt u, htu, castValue_symm_right] at h
      exact h.symm
    exact hrow j g hgD (hweak.2 hgSource) i b hgb
  · let g₀ : ∀ x, A x := fun x => Classical.choose (hD x)
    let g := Function.update g₀ (parent ((Q.constraint j).scope i)) b
    have hgD : ∀ x, g x ∈ D x := by
      intro x
      by_cases hx : x = parent ((Q.constraint j).scope i)
      · subst x
        simpa only [g, Function.update_self] using hb
      · simpa only [g, Function.update_of_ne hx] using Classical.choose_spec (hD x)
    exact hrow j g hgD (href g) i b (Function.update_self _ _ _)

end ImpDichotomy.CSP.Heterogeneous
