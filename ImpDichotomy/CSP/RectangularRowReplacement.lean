import ImpDichotomy.CSP.ConstraintForkSemantics

/-! # Simultaneous coordinate replacement in an actual rectangular table -/

namespace ImpDichotomy.CSP.Relations

variable {I : Type} {A : I → Type} [DecidableEq I] [Fintype I]
  {R : Set (∀ i, A i)}

theorem IsRectangular.mem_of_coordinateForks (hrect : IsRectangular R)
    {a b : ∀ i, A i} (ha : a ∈ R) (hab : ∀ i, (a i, b i) ∈ coordinateFork R i) : b ∈ R := by
  let patch (S : Finset I) : ∀ i, A i := fun i => if i ∈ S then b i else a i
  have hpatch : ∀ S : Finset I, patch S ∈ R := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa only [patch, Finset.notMem_empty, if_false] using ha
    | @insert i S hi ih =>
        have hmem := hrect i (patch S) ih (b i) (by
          simpa only [patch, if_neg hi] using hab i)
        have heq : Function.update (patch S) i (b i) = patch (insert i S) := by
          funext j
          by_cases hji : j = i
          · subst j
            simp only [Function.update_self, patch, Finset.mem_insert_self, if_true]
          · simp only [Function.update_of_ne hji, patch, Finset.mem_insert,
              hji, false_or]
        exact heq ▸ hmem
  have heq : patch Finset.univ = b := by
    funext i
    simp only [patch, Finset.mem_univ, if_true]
  exact heq ▸ hpatch Finset.univ

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X → Type}

theorem Constraint.satisfies_of_coordinateForks (c : Constraint X A) [DecidableEq c.Index]
    (hrect : Relations.IsRectangular c.relation) {a b : ∀ x, A x}
    (ha : c.Satisfies a)
    (hab : ∀ i, (a (c.scope i), b (c.scope i)) ∈ Relations.coordinateFork c.relation i) :
    c.Satisfies b := hrect.mem_of_coordinateForks ha hab

end ImpDichotomy.CSP.Heterogeneous
