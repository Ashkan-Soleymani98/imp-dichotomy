import ImpDichotomy.Reduction.PrimitivePositive

/-!
# Elimination of actual equality atoms by sequential label merging

Each equality merges two current label classes. All variables remain
declared; only the original constraint scopes are renamed. Every processed
equality receives equal final labels, and every equality-respecting
assignment keeps its values after that renaming. These two invariants give
exact satisfiability equivalence without dropping unused variables,
nullaries, repeated scopes or empty carriers.
-/

namespace ImpDichotomy.Reduction

variable {X D : Type}

def mergeLabels [DecidableEq X] (labels : X → X) (edge : X × X) : X → X :=
  fun x => if labels x = labels edge.1 then labels edge.2 else labels x

def mergeEqualities [DecidableEq X] : List (X × X) → (X → X) → X → X
  | [], labels => labels
  | edge :: rest, labels => mergeEqualities rest (mergeLabels labels edge)

theorem mergeLabels_preserves_equal [DecidableEq X] (labels : X → X) (edge : X × X)
    {x y : X} (h : labels x = labels y) : mergeLabels labels edge x = mergeLabels labels edge y := by
  simp only [mergeLabels, h]

theorem mergeLabels_edge [DecidableEq X] (labels : X → X) (edge : X × X) :
    mergeLabels labels edge edge.1 = mergeLabels labels edge edge.2 := by
  by_cases h : labels edge.2 = labels edge.1 <;> simp [mergeLabels, h]

theorem mergeEqualities_preserves_equal [DecidableEq X] (edges : List (X × X))
    (labels : X → X) {x y : X} (h : labels x = labels y) :
    mergeEqualities edges labels x = mergeEqualities edges labels y := by
  induction edges generalizing labels with
  | nil => exact h
  | cons edge edges ih => exact ih _ (mergeLabels_preserves_equal labels edge h)

theorem mergeEqualities_edges [DecidableEq X] (edges : List (X × X)) (labels : X → X) :
    ∀ edge ∈ edges, mergeEqualities edges labels edge.1 = mergeEqualities edges labels edge.2 := by
  induction edges generalizing labels with
  | nil => simp
  | cons edge edges ih =>
    intro pair hpair
    rcases List.mem_cons.mp hpair with rfl | hpair
    · exact mergeEqualities_preserves_equal edges _ (mergeLabels_edge labels pair)
    · exact ih _ pair hpair

theorem mergeLabels_preserves_assignment [DecidableEq X] (labels : X → X) (edge : X × X)
    (assignment : X → D) (hlabels : ∀ x, assignment (labels x) = assignment x)
    (hedge : assignment edge.1 = assignment edge.2) :
    ∀ x, assignment (mergeLabels labels edge x) = assignment x := by
  have hvalues : assignment (labels edge.1) = assignment (labels edge.2) :=
    (hlabels edge.1).trans (hedge.trans (hlabels edge.2).symm)
  intro x
  by_cases hx : labels x = labels edge.1
  · rw [mergeLabels, if_pos hx]
    exact (hvalues.symm.trans (congrArg assignment hx.symm)).trans (hlabels x)
  · simpa only [mergeLabels, if_neg hx] using hlabels x

theorem mergeEqualities_preserves_assignment [DecidableEq X] (edges : List (X × X))
    (labels : X → X) (assignment : X → D)
    (hlabels : ∀ x, assignment (labels x) = assignment x)
    (hedges : ∀ edge ∈ edges, assignment edge.1 = assignment edge.2) :
    ∀ x, assignment (mergeEqualities edges labels x) = assignment x := by
  induction edges generalizing labels with
  | nil => exact hlabels
  | cons edge edges ih =>
    exact ih _ (mergeLabels_preserves_assignment labels edge assignment hlabels (hedges edge List.mem_cons_self))
      (fun pair hp => hedges pair (List.mem_cons_of_mem _ hp))

structure EqualityInstance (Γ : Language D) (X : Type) where
  problem : Instance Γ X
  equalities : List (X × X)

def EqualityInstance.Solutions {Γ : Language D} (P : EqualityInstance Γ X) : Set (X → D) :=
  {assignment | assignment ∈ P.problem.Solutions ∧
    ∀ edge ∈ P.equalities, assignment edge.1 = assignment edge.2}

def EqualityInstance.eliminate [DecidableEq X] {Γ : Language D} (P : EqualityInstance Γ X) : Instance Γ X :=
  P.problem.renameVariables (mergeEqualities P.equalities id)

theorem EqualityInstance.solution_eliminate [DecidableEq X] {Γ : Language D}
    (P : EqualityInstance Γ X) {assignment : X → D} (h : assignment ∈ P.Solutions) :
    assignment ∈ P.eliminate.Solutions := by
  apply (P.problem.mem_solutions_renameVariables _ _).mpr
  have heq : assignment ∘ mergeEqualities P.equalities id = assignment :=
    funext (mergeEqualities_preserves_assignment P.equalities id assignment (fun _ => rfl) h.2)
  exact heq.symm ▸ h.1

theorem EqualityInstance.solution_of_eliminate [DecidableEq X] {Γ : Language D}
    (P : EqualityInstance Γ X) {assignment : X → D} (h : assignment ∈ P.eliminate.Solutions) :
    assignment ∘ mergeEqualities P.equalities id ∈ P.Solutions := by
  refine ⟨(P.problem.mem_solutions_renameVariables _ _).mp h, ?_⟩
  intro edge hedge
  exact congrArg assignment (mergeEqualities_edges P.equalities id edge hedge)

theorem EqualityInstance.eliminate_satisfiable_iff [DecidableEq X] {Γ : Language D}
    (P : EqualityInstance Γ X) : P.eliminate.Solutions.Nonempty ↔ P.Solutions.Nonempty :=
  ⟨fun ⟨assignment, h⟩ => ⟨_, P.solution_of_eliminate h⟩,
    fun ⟨assignment, h⟩ => ⟨assignment, P.solution_eliminate h⟩⟩

@[simp] theorem EqualityInstance.eliminate_constraint_count [DecidableEq X] {Γ : Language D}
    (P : EqualityInstance Γ X) : P.eliminate.constraints.length = P.problem.constraints.length :=
  P.problem.constraints_length_renameVariables _

end ImpDichotomy.Reduction
