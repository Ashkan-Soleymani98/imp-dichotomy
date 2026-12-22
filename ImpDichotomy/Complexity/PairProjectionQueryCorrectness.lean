import ImpDichotomy.Complexity.MachinePairProjectionQueries

/-! # Exact graph words emitted by the local projection-query program -/

namespace ImpDichotomy.Complexity.PairProjectionMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D Q A B C : Type} {k n d : ℕ}

theorem product_map_ofFn {l r : ℕ} (f : Fin l → A) (g : Fin r → B) (h : A × B → C) :
    ((List.ofFn f).product (List.ofFn g)).map h = List.ofFn (fun i : Fin (l*r) =>
      h (f (finProdFinEquiv.symm i).1,g (finProdFinEquiv.symm i).2)) := by
  simp only [List.product,List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def]
  conv_rhs => rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext b
  have hi : (⟨a.val*r+b.val,by nlinarith [a.isLt,b.isLt]⟩ : Fin (l*r))=finProdFinEquiv (a,b) := by
    apply Fin.ext
    change a.val*r+b.val=b.val+r*a.val
    ac_rfl
  rw [hi,Equiv.symm_apply_apply]

def edgeAt (domain : D ≃ Fin k) (solver : List (ℕ × D) × Q → Bool)
    (S T : SmallSupport (Fin n) d) (context : Q) : ComponentRecipeMachine.Edges (k^S.val.card) (k^T.val.card) :=
  fun i j => solver (((pairScopePins S.val T.val (finiteScopeIndex S.val) (finiteScopeIndex T.val)
    ((finiteAssignmentIndex domain S.val).symm i) ((finiteAssignmentIndex domain T.val).symm j)).map
      (fun p => (p.1.val,p.2))),context)

theorem bits_exact (domain : D ≃ Fin k) (solver : List (ℕ × D) × Q → Bool)
    (S T : SmallSupport (Fin n) d) (context : Q) :
    bits domain d solver ((SparseQueryMachine.supportData S.val,SparseQueryMachine.supportData T.val),context) =
      ComponentRecipeMachine.word (edgeAt domain solver S T context) := by
  unfold bits coordinatePairs
  rw [IndicatorCoordinateMachine.coordinatesForScope_exact,IndicatorCoordinateMachine.coordinatesForScope_exact,
    List.map_ofFn,List.map_ofFn,product_map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [answer,edgeAt,Function.comp_def]
  rw [ScopePinMachine.pairPins_coordinateData]

theorem recipes_exact (domain : D ≃ Fin k) (solver : List (ℕ × D) × Q → Bool)
    (S T : SmallSupport (Fin n) d) (context : Q) :
    recipes domain d solver ((SparseQueryMachine.supportData S.val,SparseQueryMachine.supportData T.val),context) =
      ComponentRecipeMachine.recipes (edgeAt domain solver S T context) := by
  rw [recipes_of_bounded domain d solver _ (by simpa [SparseQueryMachine.supportData] using S.property)
    (by simpa [SparseQueryMachine.supportData] using T.property)]
  rw [bits_exact domain solver S T context]
  have hs : (SparseQueryMachine.supportData S.val).length=S.val.card := by simp [SparseQueryMachine.supportData]
  have ht : (SparseQueryMachine.supportData T.val).length=T.val.card := by simp [SparseQueryMachine.supportData]
  rw [hs,ht]
  exact ComponentRecipeMachine.fromBits_word _

end ImpDichotomy.Complexity.PairProjectionMachine
