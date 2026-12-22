import ImpDichotomy.CSP.ExpandedDomainConsistency
import ImpDichotomy.CSP.NativeScopedSystems
import ImpDichotomy.CSP.TreeDuality

/-!
# Actual current-domain rows in expanded coverings

Every copied constraint obtains a coherent row by an actual parent-domain
assignment. This also retains feasible nullary constraints in the physical
scoped adapter, a condition which one-consistency alone cannot detect.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y : Type} {A : X → Type} {m l : ℕ} {P : System X A m}
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}

theorem ExpandedCovering.rowsOn (hcover : ExpandedCovering P parent Q)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ x, Set (A x)) (hD : ∀ x, (D x).Nonempty)
    (hP : ∀ j, ∃ t ∈ (P.constraint j).relation, (P.constraint j).CoherentTuple t ∧
      ∀ i, t i ∈ D ((P.constraint j).scope i)) :
    ∀ j, ∃ t ∈ (Q.constraint j).relation, (Q.constraint j).CoherentTuple t ∧
      ∀ i, t i ∈ D (parent ((Q.constraint j).scope i)) := by
  classical
  have hrow (j : Fin l) (g : ∀ x, A x) (hg : ∀ x, g x ∈ D x)
      (hgood : ((Q.constraint j).pushForward parent).Satisfies g) :
      ∃ t ∈ (Q.constraint j).relation, (Q.constraint j).CoherentTuple t ∧
        ∀ i, t i ∈ D (parent ((Q.constraint j).scope i)) := by
    refine ⟨fun i => g (parent ((Q.constraint j).scope i)), hgood, ?_, fun i => hg _⟩
    intro i i' e
    have h := castValue_assignment (congrArg parent e) g
    rw [castValue_comp parent e] at h
    exact h
  intro j
  rcases hcover.constraint j with ⟨_, source, hweak⟩ | ⟨_, href⟩
  · obtain ⟨t, ht, _, htD⟩ := hP source
    obtain ⟨g, hgD, hgt⟩ := (P.constraint source).exists_assignment_realizing_in_domains
      (hinj source) D hD t htD
    have hgSource : (P.constraint source).Satisfies g := by
      change (fun q => g ((P.constraint source).scope q)) ∈ (P.constraint source).relation
      rwa [funext hgt]
    exact hrow j g hgD (hweak.2 hgSource)
  · let g : ∀ x, A x := fun x => Classical.choose (hD x)
    exact hrow j g (fun x => Classical.choose_spec (hD x)) (href g)

theorem System.toScoped_nullaryFeasible_of_rows
    {D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {A₀ : X → Finset D} (P : System X (fun x => (A₀ x : Set D)) m)
    (hrows : ∀ j, ∃ t ∈ (P.constraint j).relation, (P.constraint j).CoherentTuple t) :
    P.toScoped.NullaryFeasible := by
  intro c hc _
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
  obtain ⟨t, ht, hcoh⟩ := hrows j
  exact ⟨_, (P.constraint j).physicalRow_mem_toScoped ht hcoh⟩

end ImpDichotomy.CSP.Heterogeneous
