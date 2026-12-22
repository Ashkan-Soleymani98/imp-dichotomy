import ImpDichotomy.Complexity.MachineGeneratorPruning
import ImpDichotomy.Complexity.MachineGeneratorOperation
import ImpDichotomy.Complexity.MachineFold
import ImpDichotomy.Complexity.MachineUnaryNat

/-! # Actual bounded-state algebraic generator closure rounds

Tuple arity and the finite operation are fixed program parameters. Every
round enumerates actual tuples of retained arrays, applies the operation by
dynamic coordinate lookup, and Gaussian-prunes by actual indicator rows.
The all-data prefix invariant bounds retained arrays by their original
input size or the explicit declaration length, and count by the number of
supplied indicator coordinates. No solver or time oracle is supplied.
-/

namespace ImpDichotomy.Complexity.GeneratorClosureMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {q k : ℕ}

abbrev Point := List D
abbrev Points := List (List D)
abbrev Coordinates := List (SparseQueryMachine.DomainCoordinate D)
abbrev Context := List Unit × Coordinates (D := D)
abbrev State := Context (D := D) × Points (D := D)
abbrev pointEncoding := GeneratorIndicatorMachine.valuesEncoding (D := D)
abbrev pointsEncoding := FoldMachine.listEncoding (pointEncoding (D := D))
def contextEncoding := ProductMachine.encoding UnitVectorMachine.columnsEncoding (GeneratorIndicatorMachine.coordinatesEncoding (D := D))
def stateEncoding := ProductMachine.encoding (contextEncoding (D := D)) (pointsEncoding (D := D))

def images (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (state : State (D := D)) : Points (D := D) :=
  (FixedTupleMachine.tuples state.2 k).map (fun tuple => GeneratorOperationMachine.apply enumeration t (tuple,state.1.1))

noncomputable def imagesComputableInPolyTime (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) :
    TM2ComputableInPolyTime (stateEncoding (D := D)) (pointsEncoding (D := D)) (images enumeration t) := by
  have hc := productFirstTotalComputableInPolyTime (contextEncoding (D := D)) (pointsEncoding (D := D))
  have hb := productSecondTotalComputableInPolyTime (contextEncoding (D := D)) (pointsEncoding (D := D))
  have hd := MachineComposition.comp hc (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding
    (GeneratorIndicatorMachine.coordinatesEncoding (D := D)))
  have ht := MachineComposition.comp hb (FixedTupleMachine.computableInPolyTime (pointEncoding (D := D)) k)
  have hm := encodedListMapWithContextComputableInPolyTime (GeneratorOperationMachine.tupleEncoding (D := D))
    (pointEncoding (D := D)) UnitVectorMachine.columnsEncoding (GeneratorOperationMachine.apply enumeration t)
    (GeneratorOperationMachine.applyComputableInPolyTime enumeration t)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht hd) hm

def step (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (pair : Unit × State (D := D)) : State (D := D) :=
  (pair.2.1,GeneratorPruningMachine.prune enumeration (pair.2.2++images enumeration t pair.2,pair.2.1.2))

noncomputable def stepComputableInPolyTime (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (step enumeration t) := by
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D))
  have hc := MachineComposition.comp hs (productFirstTotalComputableInPolyTime (contextEncoding (D := D)) (pointsEncoding (D := D)))
  have hb := MachineComposition.comp hs (productSecondTotalComputableInPolyTime (contextEncoding (D := D)) (pointsEncoding (D := D)))
  have hi := MachineComposition.comp hs (imagesComputableInPolyTime enumeration t)
  have hcat := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hi)
    (FoldMachine.appendComputableInPolyTime (pointEncoding (D := D)))
  have hcoords := MachineComposition.comp hc (productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding
    (GeneratorIndicatorMachine.coordinatesEncoding (D := D)))
  have hprune := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcat hcoords)
    (GeneratorPruningMachine.computableInPolyTime enumeration)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hprune

theorem point_length (point : Point (D := D)) : ((pointEncoding (D := D)).encode point).length=2*point.length := by
  change (FoldMachine.encodeList (singletonEncoding D) point).length=_
  rw [CertificateListMachine.encodeList_singleton,CertificateListMachine.recode_length]

theorem images_length_le (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (state : State (D := D))
    (point : Point (D := D)) (h : point∈images enumeration t state) :
    ((pointEncoding (D := D)).encode point).length≤(UnitVectorMachine.columnsEncoding.encode state.1.1).length := by
  obtain ⟨tuple,_,rfl⟩ := List.mem_map.mp h
  rw [point_length]
  change _≤(UnaryNatMachine.encoding.encode state.1.1).length
  rw [UnaryNatMachine.encoding_length]
  exact Nat.mul_le_mul_left 2 (GeneratorOperationMachine.apply_length_le enumeration t _)

theorem step_count (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (a : Unit) (state : State (D := D)) :
    (step enumeration t (a,state)).2.length≤state.1.2.length := GeneratorPruningMachine.length_le _ _ _

theorem step_points (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (a : Unit) (state : State (D := D)) (N : ℕ)
    (hold : ∀point∈state.2,((pointEncoding (D := D)).encode point).length≤N)
    (hdecl : (UnitVectorMachine.columnsEncoding.encode state.1.1).length≤N) :
    ∀point∈(step enumeration t (a,state)).2,((pointEncoding (D := D)).encode point).length≤N := by
  intro point hp
  have hmem := GeneratorPruningMachine.mem_source enumeration _ state.1.2 point hp
  rcases List.mem_append.mp hmem with h|h
  · exact hold point h
  · exact (images_length_le enumeration t state point h).trans hdecl

theorem fold_bounds (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) (xs : List Unit) (state : State (D := D)) (N : ℕ)
    (hcount : state.2.length≤N) (hpoints : ∀point∈state.2,((pointEncoding (D := D)).encode point).length≤N)
    (hcoords : state.1.2.length≤N) (hdecl : (UnitVectorMachine.columnsEncoding.encode state.1.1).length≤N) :
    (FoldMachine.fold (step enumeration t) xs state).1=state.1 ∧
    (FoldMachine.fold (step enumeration t) xs state).2.length≤N ∧
    ∀point∈(FoldMachine.fold (step enumeration t) xs state).2,((pointEncoding (D := D)).encode point).length≤N := by
  induction xs generalizing state with
  | nil => exact ⟨rfl,hcount,hpoints⟩
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    exact ih (step enumeration t (a,state)) ((step_count enumeration t a state).trans hcoords)
      (step_points enumeration t a state N hpoints hdecl) hcoords hdecl

theorem prefixSizeBound (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (stateEncoding (D := D)) (step enumeration t) ((Polynomial.X+1)^2) := by
  intro xs state before after _
  let N := ((FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D))).encode (xs,state)).length
  have hN : N=(FoldMachine.encodeList (singletonEncoding Unit) xs).length+
      ((contextEncoding (D := D)).encode state.1).length+((pointsEncoding (D := D)).encode state.2).length+2 := by
    simp only [N,FoldMachine.inputEncoding,stateEncoding,ProductMachine.encoding_length,FoldMachine.listEncoding]
    omega
  have hctx : ((contextEncoding (D := D)).encode state.1).length≤N := by omega
  have hpts : ((pointsEncoding (D := D)).encode state.2).length≤N := by omega
  have hcount := (FoldMachine.length_le_encodeList_length (pointEncoding (D := D)) state.2).trans hpts
  have hp : ∀point∈state.2,((pointEncoding (D := D)).encode point).length≤N :=
    fun point h => (FoldMachine.item_length_le_encodeList_length (pointEncoding (D := D)) state.2 point h).trans hpts
  have hdec : (UnitVectorMachine.columnsEncoding.encode state.1.1).length≤N := by
    rw [contextEncoding,ProductMachine.encoding_length] at hctx
    omega
  have hc : state.1.2.length≤N := by
    have hl := FoldMachine.length_le_encodeList_length (IndicatorCoordinateMachine.coordinateEncoding (D := D)) state.1.2
    rw [contextEncoding,ProductMachine.encoding_length] at hctx
    change state.1.2.length≤((GeneratorIndicatorMachine.coordinatesEncoding (D := D)).encode state.1.2).length at hl
    omega
  obtain ⟨hkeep,hnumber,hitems⟩:=fold_bounds enumeration t before state N hcount hp hc hdec
  have hlist : ((pointsEncoding (D := D)).encode (FoldMachine.fold (step enumeration t) before state).2).length≤N*(N+1) := by
    change (FoldMachine.encodeList (pointEncoding (D := D)) (FoldMachine.fold (step enumeration t) before state).2).length≤_
    rw [FoldMachine.encodeList_length]
    exact (listWeightSum_le_length_mul _ _ (N+1) (fun p hp => Nat.add_le_add_right (hitems p hp) 1)).trans
      (Nat.mul_le_mul_right _ hnumber)
  rw [stateEncoding,ProductMachine.encoding_length,hkeep]
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  change ((contextEncoding (D := D)).encode state.1).length+_+1≤(N+1)^2
  nlinarith

noncomputable def roundsComputableInPolyTime (enumeration : D ≃ Fin q) (t : (Fin k → D) → D) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (fun pair => FoldMachine.fold (step enumeration t) pair.1 pair.2) :=
  foldComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D)) (step enumeration t)
    (stepComputableInPolyTime enumeration t) ((Polynomial.X+1)^2) (prefixSizeBound enumeration t)

end ImpDichotomy.Complexity.GeneratorClosureMachine
