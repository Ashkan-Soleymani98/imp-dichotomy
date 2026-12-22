import ImpDichotomy.Algorithm.FiniteMonomialIndices

/-! # Quadratic evaluation identities from the constant, linear and quadratic moments -/

namespace ImpDichotomy

open scoped Classical BigOperators

theorem evaluationVector_two_weighted {X D E : Type} [Fintype E]
    (label : D → ℚ) (φ : X → D) (maps : E → X → D) (w : E → ℚ)
    (hconstant : ∑ e,w e=1)
    (hlinear : ∀ x,label (φ x)=∑ e,w e*label (maps e x))
    (hquadratic : ∀ x y,label (φ x)*label (φ y)=
      ∑ e,w e*(label (maps e x)*label (maps e y))) :
    evaluationVector 2 label φ=∑ e,w e • evaluationVector 2 label (maps e) := by
  have hword (xs : List X) (hlen : xs.length≤2) :
      (xs.map (label ∘ φ)).prod=∑ e,w e*(xs.map (label ∘ maps e)).prod := by
    cases xs with
    | nil => simpa using hconstant.symm
    | cons x xs =>
      cases xs with
      | nil => simpa [Function.comp_def] using hlinear x
      | cons y xs =>
        cases xs with
        | nil => simpa [Function.comp_def] using hquadratic x y
        | cons z xs => simp only [List.length_cons] at hlen; omega
  funext α
  let xs := α.val.toMultiset.toList
  have hx : (xs : Multiset X).toFinsupp=α.val := by
    simp [xs]
  have hlen : xs.length≤2 := by
    simpa only [xs,Multiset.length_toList,Finsupp.card_toMultiset] using α.property
  have heval (f : X → D) :
      (xs.map (label ∘ f)).prod=evaluationVector 2 label f α := by
    rw [Algorithm.listExponent_evaluation,hx]
    rfl
  simpa only [heval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hword xs hlen

end ImpDichotomy
