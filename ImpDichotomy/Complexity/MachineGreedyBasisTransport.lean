import ImpDichotomy.Complexity.MachineGreedyBasis

/-! # Exact transport of the actual greedy program along encoded points -/

namespace ImpDichotomy.Complexity.GreedyBasisMachine

open Algorithm LinearAlgebra

variable {A B C : Type} {N : ℕ}

theorem isInSpan_map (f : B × C → List RationalCoefficient) (ctx : C) (encode : A → B) (eval : A → Row N)
    (hmatch : ∀a,f (encode a,ctx)=RationalRowMachine.canonicalRow (eval a)) (selected : List A) (a : A) :
    isInSpan f (encode a,(selected.map encode,ctx))=rowSpanCheck (selected.map eval) (eval a) := by
  have hm : evaluateRows f (selected.map encode,ctx)=(selected.map eval).map RationalRowMachine.canonicalRow := by
    simp only [evaluateRows,List.map_map,Function.comp_def,hmatch]
  rw [isInSpan,hm,hmatch,RowSpanMachine.check_canonical]

theorem fold_map (f : B × C → List RationalCoefficient) (ctx : C) (encode : A → B) (eval : A → Row N)
    (hmatch : ∀a,f (encode a,ctx)=RationalRowMachine.canonicalRow (eval a)) (items selected : List A) :
    FoldMachine.fold (step f) (items.map encode) (selected.map encode,ctx)=
      ((items.foldl (evaluationPruneStep eval) selected).map encode,ctx) := by
  induction items generalizing selected with
  | nil => rfl
  | cons a items ih =>
    rw [List.map_cons,FoldMachine.fold_cons,step,isInSpan_map f ctx encode eval hmatch,List.foldl_cons,evaluationPruneStep]
    split
    · exact ih selected
    · simpa only [List.map_cons] using ih (a::selected)

theorem prune_map (f : B × C → List RationalCoefficient) (ctx : C) (encode : A → B) (eval : A → Row N)
    (hmatch : ∀a,f (encode a,ctx)=RationalRowMachine.canonicalRow (eval a)) (items : List A) :
    prune f (items.map encode,ctx)=(evaluationPrune eval items).map encode := by
  unfold prune
  rw [show ([] : List B)=([] : List A).map encode from rfl,fold_map f ctx encode eval hmatch]
  rfl

end ImpDichotomy.Complexity.GreedyBasisMachine
