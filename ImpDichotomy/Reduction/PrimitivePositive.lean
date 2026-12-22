import ImpDichotomy.Algebra.Homomorphisms
import ImpDichotomy.Reduction.Canonical

/-!
# Actual finite primitive-positive presentations

A presentation is an actual finite CSP instance and an ordered map of free
positions into its variables. That map may identify free positions, which
retains equality and repeated-variable semantics without a new relation
symbol. Unused variables and nullary tables are retained.
-/

namespace ImpDichotomy.Reduction

variable {D X Y : Type} {Γ : Language D} {n : ℕ}

structure PPPresentation (Γ : Language D) (n : ℕ) where
  variableCount : ℕ
  problem : Instance Γ (Fin variableCount)
  free : Fin n → Fin variableCount

def PPPresentation.relation (P : PPPresentation Γ n) : Set (Fin n → D) :=
  {a | ∃ assignment : Fin P.variableCount → D,
    assignment ∈ P.problem.Solutions ∧ assignment ∘ P.free = a}

def PPDefinable (Γ : Language D) (R : Set (Fin n → D)) : Prop :=
  ∃ P : PPPresentation Γ n, P.relation = R

noncomputable def PPPresentation.ofFinite [Fintype X]
    (P : Instance Γ X) (free : Fin n → X) : PPPresentation Γ n :=
  ⟨Fintype.card X, P.renameVariables (Fintype.equivFin X), (Fintype.equivFin X) ∘ free⟩

theorem PPPresentation.ofFinite_relation [Fintype X] (P : Instance Γ X) (free : Fin n → X) :
    (PPPresentation.ofFinite P free).relation =
      {a | ∃ assignment : X → D, assignment ∈ P.Solutions ∧ assignment ∘ free = a} := by
  ext a
  constructor
  · rintro ⟨assignment, hsol, hfree⟩
    refine ⟨assignment ∘ Fintype.equivFin X,
      (P.mem_solutions_renameVariables (Fintype.equivFin X) assignment).mp hsol, ?_⟩
    exact hfree
  · rintro ⟨assignment, hsol, hfree⟩
    let code := Fintype.equivFin X
    refine ⟨assignment ∘ code.symm, ?_, ?_⟩
    · apply (P.mem_solutions_renameVariables code _).mpr
      simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hsol
    · change (assignment ∘ code.symm) ∘ (code ∘ free) = a
      funext j
      change assignment (code.symm (code (free j))) = a j
      rw [code.symm_apply_apply]
      exact congrFun hfree j

theorem PPPresentation.relation_preserved (P : PPPresentation Γ n) {k : ℕ}
    (t : (Fin k → D) → D) (ht : Preserves Γ t) :
    Algebra.IsSubuniverse (Algebra.powerOperation t) P.relation := by
  classical
  intro rows hrows
  choose assignments hsol hfree using hrows
  refine ⟨fun x => t (fun i => assignments i x), polymorphism_maps_solutions ht P.problem assignments hsol, ?_⟩
  funext j
  change t (fun i => assignments i (P.free j)) = t (fun i => rows i j)
  exact congrArg t (funext (fun i => congrFun (hfree i) j))

theorem PPDefinable.preserved {R : Set (Fin n → D)} (hR : PPDefinable Γ R) {k : ℕ}
    (t : (Fin k → D) → D) (ht : Preserves Γ t) :
    Algebra.IsSubuniverse (Algebra.powerOperation t) R := by
  obtain ⟨P, rfl⟩ := hR
  exact P.relation_preserved t ht

end ImpDichotomy.Reduction
