import ImpDichotomy.Algorithm.SolutionBasisSearch

/-! # Greedy pruning of a supplied finite list of evaluation points -/

namespace ImpDichotomy.Algorithm

open LinearAlgebra

variable {A : Type} {N : ℕ}

def evaluationPruneStep (eval : A → Row N) (selected : List A) (item : A) : List A :=
  if rowSpanCheck (selected.map eval) (eval item) then selected else item :: selected

def evaluationPrune (eval : A → Row N) (items : List A) : List A :=
  items.foldl (evaluationPruneStep eval) []

theorem evaluationPruneStep_independent (eval : A → Row N) (selected : List A) (item : A)
    (hind : EvaluationIndependent eval selected) : EvaluationIndependent eval (evaluationPruneStep eval selected item) := by
  unfold evaluationPruneStep
  split
  · exact hind
  · rename_i hnot
    exact evaluationIndependent_cons eval selected item hind
      (fun hin => hnot ((rowSpanCheck_eq_true_iff _ _).mpr hin))

theorem evaluationPruneStep_span (eval : A → Row N) (selected : List A) (item : A) :
    selectedEvaluationSpan eval (evaluationPruneStep eval selected item) = selectedEvaluationSpan eval (item :: selected) := by
  unfold evaluationPruneStep
  split
  · rename_i hcheck
    have hin := (rowSpanCheck_eq_true_iff _ _).mp hcheck
    change rowSpan (selected.map eval) = rowSpan (eval item :: selected.map eval)
    rw [rowSpan_cons]
    exact (sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hin)).symm
  · rfl

theorem rowSpan_append_eq_sup (left right : List (Row N)) : rowSpan (left ++ right) = rowSpan left ⊔ rowSpan right := by
  have hs : {v | v ∈ left ++ right} = {v | v ∈ left} ∪ {v | v ∈ right} := by
    ext v
    simp
  rw [rowSpan, hs, Submodule.span_union]
  rfl

theorem evaluationPrune_fold_independent (eval : A → Row N) (items selected : List A)
    (hind : EvaluationIndependent eval selected) :
    EvaluationIndependent eval (items.foldl (evaluationPruneStep eval) selected) := by
  induction items generalizing selected with
  | nil => exact hind
  | cons a items ih => exact ih _ (evaluationPruneStep_independent eval selected a hind)

theorem evaluationPrune_fold_span (eval : A → Row N) (items selected : List A) :
    selectedEvaluationSpan eval (items.foldl (evaluationPruneStep eval) selected) =
      rowSpan ((items ++ selected).map eval) := by
  induction items generalizing selected with
  | nil => rfl
  | cons a items ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_append, rowSpan_append_eq_sup, List.cons_append, List.map_cons, rowSpan_cons]
    have hs := evaluationPruneStep_span eval selected a
    change rowSpan ((evaluationPruneStep eval selected a).map eval) = rowSpan (eval a :: selected.map eval) at hs
    rw [hs, rowSpan_cons]
    ac_rfl

theorem evaluationPrune_fold_sound (eval : A → Row N) (R : Set A) (items selected : List A)
    (hitems : ∀ a ∈ items, a ∈ R) (hselected : ∀ a ∈ selected, a ∈ R) :
    ∀ a ∈ items.foldl (evaluationPruneStep eval) selected, a ∈ R := by
  induction items generalizing selected with
  | nil => exact hselected
  | cons a items ih =>
    apply ih
    · intro b hb
      exact hitems b (List.mem_cons_of_mem a hb)
    · intro b hb
      unfold evaluationPruneStep at hb
      split at hb
      · exact hselected b hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact hitems b List.mem_cons_self
        · exact hselected b hb

theorem evaluationPrune_independent (eval : A → Row N) (items : List A) :
    EvaluationIndependent eval (evaluationPrune eval items) :=
  evaluationPrune_fold_independent eval items [] (evaluationIndependent_nil eval)

theorem evaluationPrune_span (eval : A → Row N) (items : List A) :
    selectedEvaluationSpan eval (evaluationPrune eval items) = selectedEvaluationSpan eval items := by
  simpa only [evaluationPrune, List.append_nil] using evaluationPrune_fold_span eval items []

theorem evaluationPrune_sound (eval : A → Row N) (R : Set A) (items : List A)
    (hitems : ∀ a ∈ items, a ∈ R) : ∀ a ∈ evaluationPrune eval items, a ∈ R :=
  evaluationPrune_fold_sound eval R items [] hitems (by simp)

theorem evaluationPrune_length_le (eval : A → Row N) (items : List A) :
    (evaluationPrune eval items).length ≤ N := evaluationIndependent_length_le eval _ (evaluationPrune_independent eval items)

end ImpDichotomy.Algorithm
