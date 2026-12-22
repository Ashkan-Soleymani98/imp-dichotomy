import ImpDichotomy.Algorithm.MonomialCodeOrder

/-! # Actual fixed-degree decreasing grlex monomial catalogue -/

namespace ImpDichotomy.Complexity.GrlexCatalogueMachine

open Turing Computability MachineComposition Algorithm

def codes (d : ℕ) (decls : List Unit) : List (List ℕ) :=
  (MonomialCodeMachine.codes d decls).insertionSort MonomialOrderMachine.Descending

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding MonomialCodeMachine.outputEncoding (codes d) :=
  MachineComposition.comp (MonomialCodeMachine.computableInPolyTime d) MonomialOrderMachine.sortComputableInPolyTime

theorem codes_replicate (n d : ℕ) : codes d (List.replicate n ()) =
    (orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d).map monomialData := by
  rw [codes,MonomialCodeMachine.codes_replicate,orderedMonomials_data]

theorem codes_ofFn (n d : ℕ) : codes d (List.replicate n ()) = List.ofFn
    (fun i => monomialData (orderedMonomialEquiv (MonomialOrder.degLex (σ := Fin n)) d i)) := by
  rw [codes_replicate]
  change _ = List.ofFn (fun i => monomialData ((orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d).get i))
  simpa only [List.get_eq_getElem] using
    (List.ofFn_getElem_eq_map (orderedMonomials (MonomialOrder.degLex (σ := Fin n)) d) monomialData).symm

theorem codes_length (n d : ℕ) : (codes d (List.replicate n ())).length=(n+d).choose d := by
  rw [codes_replicate,List.length_map,orderedMonomials_length]

end ImpDichotomy.Complexity.GrlexCatalogueMachine
