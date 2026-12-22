import ImpDichotomy.Reduction.EqualityElimination
import Mathlib.Algebra.BigOperators.Fin

/-!
# Actual pp-gadget substitution with fresh variable copies

Each source constraint receives exactly the variables of its supplied
finite gadget. Equality atoms attach all ordered free positions to their
original scoped variables. Internal variables of distinct copies are
disjoint. This exact allocation also handles empty carriers, zero-sized
gadgets, nullaries and repeated free/scope positions.
-/

namespace ImpDichotomy.Reduction.PPSubstitution

variable {D X : Type} {Γ Δ : Language D}

abbrev Gadgets (Γ Δ : Language D) := ∀ r : Fin Δ.relationCount, PPPresentation Γ (Δ.arity r)

abbrev Variables (gadgets : Gadgets Γ Δ) (P : Instance Δ X) :=
  X ⊕ ((i : Fin P.constraints.length) × Fin (gadgets (P.constraints.get i).symbol).variableCount)

def copyVariable (gadgets : Gadgets Γ Δ) (P : Instance Δ X) (i : Fin P.constraints.length)
    (x : Fin (gadgets (P.constraints.get i).symbol).variableCount) : Variables gadgets P :=
  .inr ⟨i, x⟩

def copyConstraints (gadgets : Gadgets Γ Δ) (P : Instance Δ X) (i : Fin P.constraints.length) :
    List (Constraint Γ (Variables gadgets P)) :=
  ((gadgets (P.constraints.get i).symbol).problem.renameVariables (copyVariable gadgets P i)).constraints

def boundaryEdges (gadgets : Gadgets Γ Δ) (P : Instance Δ X) (i : Fin P.constraints.length) :
    List (Variables gadgets P × Variables gadgets P) :=
  List.ofFn (fun j => (Sum.inl ((P.constraints.get i).scope j),
    copyVariable gadgets P i ((gadgets (P.constraints.get i).symbol).free j)))

def expanded (gadgets : Gadgets Γ Δ) (P : Instance Δ X) : EqualityInstance Γ (Variables gadgets P) :=
  ⟨⟨(List.finRange P.constraints.length).flatMap (copyConstraints gadgets P)⟩,
    (List.finRange P.constraints.length).flatMap (boundaryEdges gadgets P)⟩

theorem copy_solutions (gadgets : Gadgets Γ Δ) (P : Instance Δ X)
    (assignment : Variables gadgets P → D)
    (h : assignment ∈ (expanded gadgets P).Solutions) (i : Fin P.constraints.length) :
    assignment ∘ copyVariable gadgets P i ∈ (gadgets (P.constraints.get i).symbol).problem.Solutions := by
  apply ((gadgets (P.constraints.get i).symbol).problem.mem_solutions_renameVariables _ _).mp
  intro c hc
  exact h.1 c (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩)

theorem boundary_values (gadgets : Gadgets Γ Δ) (P : Instance Δ X)
    (assignment : Variables gadgets P → D)
    (h : assignment ∈ (expanded gadgets P).Solutions) (i : Fin P.constraints.length)
    (j : Fin (Δ.arity (P.constraints.get i).symbol)) :
    assignment (Sum.inl ((P.constraints.get i).scope j)) =
      assignment (copyVariable gadgets P i ((gadgets (P.constraints.get i).symbol).free j)) := by
  apply h.2 (Sum.inl ((P.constraints.get i).scope j),
    copyVariable gadgets P i ((gadgets (P.constraints.get i).symbol).free j))
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_ofFn.mpr ⟨j, rfl⟩⟩

theorem source_solution (gadgets : Gadgets Γ Δ)
    (hdef : ∀ r, (gadgets r).relation = (Δ.table r : Set (Fin (Δ.arity r) → D)))
    (P : Instance Δ X) (assignment : Variables gadgets P → D)
    (h : assignment ∈ (expanded gadgets P).Solutions) :
    assignment ∘ Sum.inl ∈ P.Solutions := by
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
  have hmem : ((assignment ∘ Sum.inl) ∘ (P.constraints.get i).scope) ∈
      (gadgets (P.constraints.get i).symbol).relation := by
    refine ⟨assignment ∘ copyVariable gadgets P i, copy_solutions gadgets P assignment h i, ?_⟩
    funext j
    exact (boundary_values gadgets P assignment h i j).symm
  rw [hdef] at hmem
  exact hmem

theorem exists_expanded_solution (gadgets : Gadgets Γ Δ)
    (hdef : ∀ r, (gadgets r).relation = (Δ.table r : Set (Fin (Δ.arity r) → D)))
    (P : Instance Δ X) (assignment : X → D) (h : assignment ∈ P.Solutions) :
    ∃ expandedAssignment : Variables gadgets P → D,
      expandedAssignment ∈ (expanded gadgets P).Solutions ∧ expandedAssignment ∘ Sum.inl = assignment := by
  classical
  have hchoices (i : Fin P.constraints.length) :
      ∃ child : Fin (gadgets (P.constraints.get i).symbol).variableCount → D,
        child ∈ (gadgets (P.constraints.get i).symbol).problem.Solutions ∧
          child ∘ (gadgets (P.constraints.get i).symbol).free = assignment ∘ (P.constraints.get i).scope := by
    change (assignment ∘ (P.constraints.get i).scope) ∈ (gadgets (P.constraints.get i).symbol).relation
    rw [hdef]
    exact h (P.constraints.get i) (List.get_mem _ _)
  choose child hchild hfree using hchoices
  let value : Variables gadgets P → D
    | .inl x => assignment x
    | .inr ⟨i, x⟩ => child i x
  refine ⟨value, ⟨?_, ?_⟩, rfl⟩
  · intro c hc
    obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hc
    exact ((gadgets (P.constraints.get i).symbol).problem.mem_solutions_renameVariables
      (copyVariable gadgets P i) value).mpr (hchild i) c hc
  · intro edge hedge
    obtain ⟨i, _, hedge⟩ := List.mem_flatMap.mp hedge
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hedge
    exact (congrFun (hfree i) j).symm

theorem satisfiable_iff (gadgets : Gadgets Γ Δ)
    (hdef : ∀ r, (gadgets r).relation = (Δ.table r : Set (Fin (Δ.arity r) → D)))
    (P : Instance Δ X) :
    (expanded gadgets P).Solutions.Nonempty ↔ P.Solutions.Nonempty := by
  constructor
  · rintro ⟨assignment, h⟩
    exact ⟨assignment ∘ Sum.inl, source_solution gadgets hdef P assignment h⟩
  · rintro ⟨assignment, h⟩
    obtain ⟨value, hvalue, _⟩ := exists_expanded_solution gadgets hdef P assignment h
    exact ⟨value, hvalue⟩

theorem variable_count [Fintype X] (gadgets : Gadgets Γ Δ) (P : Instance Δ X) :
    Fintype.card (Variables gadgets P) = Fintype.card X +
      ∑ i : Fin P.constraints.length, (gadgets (P.constraints.get i).symbol).variableCount := by
  simp [Variables, Fintype.card_sum, Fintype.card_sigma]

theorem constraint_count (gadgets : Gadgets Γ Δ) (P : Instance Δ X) :
    (expanded gadgets P).problem.constraints.length =
      ∑ i : Fin P.constraints.length, (gadgets (P.constraints.get i).symbol).problem.constraints.length := by
  simp [expanded, copyConstraints, Instance.renameVariables]
  exact (Fin.sum_univ_def _).symm

theorem equality_count (gadgets : Gadgets Γ Δ) (P : Instance Δ X) :
    (expanded gadgets P).equalities.length = ∑ i : Fin P.constraints.length, Δ.arity (P.constraints.get i).symbol := by
  simp [expanded, boundaryEdges]
  exact (Fin.sum_univ_def _).symm

end ImpDichotomy.Reduction.PPSubstitution
