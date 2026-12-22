import ImpDichotomy.Complexity.MachineGeneratorClosure
import ImpDichotomy.Complexity.MachineGreedyBasisTransport

/-! # Complete binary indicator-basis output from algebraic generators

The machine constructs all fixed-degree indicator coordinates, prunes the
supplied generator arrays, executes one more closure round than their count,
and returns actual retained arrays. Every loop is explicit and every runtime
certificate is unconditional on raw inputs.
-/

namespace ImpDichotomy.Complexity.FiniteGeneratorClosureMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra
open GeneratorClosureMachine

variable {D : Type} [Fintype D] {q k n : ℕ}

def encoding := ProductMachine.encoding UnitVectorMachine.columnsEncoding (pointsEncoding (D := D))

def setup (enumeration : D ≃ Fin q) (d : ℕ) (input : List Unit × Points (D := D)) : List Unit × State (D := D) :=
  let coords:=IndicatorCoordinateMachine.coordinates enumeration d input.1
  (coords.map (fun _ => ())++[()],((input.1,coords),GeneratorPruningMachine.prune enumeration (input.2,coords)))

noncomputable def setupComputableInPolyTime (enumeration : D ≃ Fin q) (d : ℕ) :
    TM2ComputableInPolyTime (encoding (D := D))
      (FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D))) (setup enumeration d) := by
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (pointsEncoding (D := D))
  have hp := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (pointsEncoding (D := D))
  have hc := MachineComposition.comp hd (IndicatorCoordinateMachine.computableInPolyTime enumeration d)
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hc
  have hselected := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hc)
    (GeneratorPruningMachine.computableInPolyTime enumeration)
  have hstate := fanoutComputableInPolyTime ProductMachine.Symbol.separator hctx hselected
  have hunits := MachineComposition.comp hc (encodedListMapComputableInPolyTime
    (IndicatorCoordinateMachine.coordinateEncoding (D := D)) (singletonEncoding Unit) (fun _ => ())
    (constantEncodedComputableInPolyTime (IndicatorCoordinateMachine.coordinateEncoding (D := D)) (singletonEncoding Unit) ()))
  have hlast := constantEncodedComputableInPolyTime (encoding (D := D)) UnitVectorMachine.columnsEncoding [()]
  have hmarkers := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hunits hlast)
    (FoldMachine.appendComputableInPolyTime (singletonEncoding Unit))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hmarkers hstate

def basis (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (input : List Unit × Points (D := D)) : Points (D := D) :=
  (FoldMachine.fold (GeneratorClosureMachine.step enumeration t) (setup enumeration d input).1 (setup enumeration d input).2).2

noncomputable def computableInPolyTime (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) :
    TM2ComputableInPolyTime (encoding (D := D)) (pointsEncoding (D := D)) (basis enumeration d t) := by
  have h := MachineComposition.comp
    (MachineComposition.comp (setupComputableInPolyTime enumeration d) (roundsComputableInPolyTime enumeration t))
    (productSecondTotalComputableInPolyTime (contextEncoding (D := D)) (pointsEncoding (D := D)))
  exact h

theorem prune_canonical (enumeration : D ≃ Fin q) (d : ℕ) (G : List (Fin n → D)) :
    GeneratorPruningMachine.prune enumeration
      (G.map List.ofFn,SparseQueryMachine.domainCoordinateArray (n := n) enumeration d)=
      (evaluationPrune (FiniteGeneratorClosure.column enumeration d) G).map List.ofFn :=
  GreedyBasisMachine.prune_map (GeneratorIndicatorMachine.feature enumeration)
    (SparseQueryMachine.domainCoordinateArray (n := n) enumeration d) List.ofFn
    (FiniteGeneratorClosure.column enumeration d) (GeneratorIndicatorMachine.row_canonical enumeration) G

theorem images_canonical (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (G : List (Fin n → D)) :
    GeneratorClosureMachine.images enumeration t
      ((List.replicate n (),SparseQueryMachine.domainCoordinateArray (n := n) enumeration d),G.map List.ofFn)=
      (GeneratorClosure.images (coordinatewise t) G).map List.ofFn := by
  rw [GeneratorClosureMachine.images,FixedTupleMachine.tuples_map_local]
  simp only [List.map_map,Function.comp_def,GeneratorClosure.images]
  apply List.map_congr_left
  intro a _
  exact GeneratorOperationMachine.apply_canonical enumeration t a

theorem step_canonical (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (G : List (Fin n → D)) :
    GeneratorClosureMachine.step enumeration t ((),
      ((List.replicate n (),SparseQueryMachine.domainCoordinateArray (n := n) enumeration d),G.map List.ofFn))=
      ((List.replicate n (),SparseQueryMachine.domainCoordinateArray (n := n) enumeration d),
        (GeneratorClosure.step (FiniteGeneratorClosure.column enumeration d) (coordinatewise t) G).map List.ofFn) := by
  unfold GeneratorClosureMachine.step
  rw [images_canonical,← List.map_append,prune_canonical]
  rfl

theorem rounds_canonical (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D)
    (G : List (Fin n → D)) (rounds : ℕ) :
    FoldMachine.fold (GeneratorClosureMachine.step enumeration t) (List.replicate rounds ())
      ((List.replicate n (),SparseQueryMachine.domainCoordinateArray (n := n) enumeration d),
        (evaluationPrune (FiniteGeneratorClosure.column enumeration d) G).map List.ofFn)=
      ((List.replicate n (),SparseQueryMachine.domainCoordinateArray (n := n) enumeration d),
        (GeneratorClosure.run (FiniteGeneratorClosure.column enumeration d) (coordinatewise t) G rounds).map List.ofFn) := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
    rw [List.replicate_succ',FoldMachine.fold_append,ih,FoldMachine.fold_cons,FoldMachine.fold_nil,step_canonical]
    rfl

theorem basis_canonical (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (G : List (Fin n → D)) :
    basis enumeration d t (List.replicate n (),G.map List.ofFn)=
      (FiniteGeneratorClosure.basis enumeration d t G).map List.ofFn := by
  have hmarkers : ((SparseQueryMachine.domainCoordinateArray (n := n) enumeration d).map (fun _ => ())++[()])=
      List.replicate ((finiteIndicatorCoordinates (n := n) enumeration d).length+1) () := by
    simp only [SparseQueryMachine.domainCoordinateArray,List.map_map,Function.comp_def,List.map_const']
    rw [List.replicate_succ']
  rw [basis,setup,IndicatorCoordinateMachine.coordinates_replicate,prune_canonical,hmarkers,rounds_canonical]
  rfl

theorem basis_spec (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (G : List (Fin n → D)) :
    ∃ out : List (Fin n → D),
      basis enumeration d t (List.replicate n (),G.map List.ofFn)=out.map List.ofFn ∧
      (∀φ∈out,φ∈Algebra.generated (coordinatewise t) {φ | φ∈G}) ∧
      EvaluationIndependent (FiniteGeneratorClosure.column enumeration d) out ∧
      out.length≤Module.finrank ℚ (IndicatorSpace (Fin n) D d) ∧
      indicatorSpan d {φ | φ∈out}=indicatorSpan d (Algebra.generated (coordinatewise t) {φ | φ∈G}) := by
  exact ⟨FiniteGeneratorClosure.basis enumeration d t G,basis_canonical enumeration d t G,
    FiniteGeneratorClosure.basis_spec enumeration d t G⟩

end ImpDichotomy.Complexity.FiniteGeneratorClosureMachine
