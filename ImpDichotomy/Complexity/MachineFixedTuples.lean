import ImpDichotomy.Complexity.MachineIndexedPolynomial
import ImpDichotomy.Complexity.MachineListFlatten
import ImpDichotomy.Complexity.MachineListMapContext
import ImpDichotomy.Complexity.MachineEncodedListReverse
import ImpDichotomy.Complexity.MachineConstantWord
import ImpDichotomy.Algorithm.ProjectionOracle

/-! # Actual fixed-degree tuple enumeration

The tuple length is fixed in the program, and each level traverses the actual
input alphabet list. No binary input number controls a value-sized loop.
The ordering agrees with the existing `localTuples` constructor.
-/

namespace ImpDichotomy.Complexity.FixedTupleMachine

open Turing Computability MachineComposition

variable {A : Type}

def tuples (alphabet : List A) : ℕ → List (List A)
  | 0 => [[]]
  | j+1 => alphabet.flatMap (fun a => (tuples alphabet j).map (fun tail => a::tail))

def extend (pair : A × List (List A)) : List (List A) := pair.2.map (fun tail => pair.1::tail)

noncomputable def extendComputableInPolyTime (ea : FinEncoding A) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (FoldMachine.listEncoding (FoldMachine.listEncoding ea)))
      (FoldMachine.listEncoding (FoldMachine.listEncoding ea)) extend := by
  have hcons := MachineComposition.comp (productSwapComputableInPolyTime (FoldMachine.listEncoding ea) ea)
    (EncodedListReverseMachine.stepComputableInPolyTime ea)
  have hm := encodedListMapWithContextComputableInPolyTime (FoldMachine.listEncoding ea)
    (FoldMachine.listEncoding ea) ea (fun pair : List A × A => pair.2::pair.1) hcons
  simpa only [Function.comp_def,extend,EncodedListReverseMachine.step] using MachineComposition.comp
    (productSwapComputableInPolyTime ea (FoldMachine.listEncoding (FoldMachine.listEncoding ea))) hm

noncomputable def computableInPolyTime (ea : FinEncoding A) : (j : ℕ) →
    TM2ComputableInPolyTime (FoldMachine.listEncoding ea)
      (FoldMachine.listEncoding (FoldMachine.listEncoding ea)) (fun xs => tuples xs j)
  | 0 => constantEncodedComputableInPolyTime (FoldMachine.listEncoding ea)
      (FoldMachine.listEncoding (FoldMachine.listEncoding ea)) [[]]
  | j+1 => by
    have ht := computableInPolyTime ea j
    have hin := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
      (idComputableInPolyTime (FoldMachine.listEncoding ea)) ht
    have hm := encodedListMapWithContextComputableInPolyTime ea
      (FoldMachine.listEncoding (FoldMachine.listEncoding ea))
      (FoldMachine.listEncoding (FoldMachine.listEncoding ea)) extend (extendComputableInPolyTime ea)
    have hf := MachineComposition.comp (MachineComposition.comp hin hm)
      (ListFlattenMachine.computableInPolyTime (FoldMachine.listEncoding ea))
    simpa only [Function.comp_def,tuples,extend,List.flatMap_def] using hf

def candidates (alphabet : List A) : ℕ → List (List A)
  | 0 => tuples alphabet 0
  | d+1 => candidates alphabet d ++ tuples alphabet (d+1)

noncomputable def candidatesComputableInPolyTime (ea : FinEncoding A) : (d : ℕ) →
    TM2ComputableInPolyTime (FoldMachine.listEncoding ea)
      (FoldMachine.listEncoding (FoldMachine.listEncoding ea)) (fun xs => candidates xs d)
  | 0 => computableInPolyTime ea 0
  | d+1 => by
    have h := MachineComposition.comp (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
      (candidatesComputableInPolyTime ea d) (computableInPolyTime ea (d+1)))
      (FoldMachine.appendComputableInPolyTime (FoldMachine.listEncoding ea))
    simpa only [Function.comp_def,candidates] using h

theorem candidates_eq_range (alphabet : List A) (d : ℕ) :
    candidates alphabet d=(List.range (d+1)).flatMap (tuples alphabet) := by
  induction d with
  | zero => simp [candidates,List.range_succ]
  | succ d ih => simp only [candidates,ih,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem tuples_map_local {B : Type} (alphabet : List B) (f : B → A) (j : ℕ) :
    tuples (alphabet.map f) j = (Algorithm.localTuples alphabet j).map (fun a => List.ofFn (fun i => f (a i))) := by
  induction j with
  | zero => simp [tuples,Algorithm.localTuples,List.ofFn_zero]
  | succ j ih =>
    simp only [tuples,Algorithm.localTuples,ih,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
    congr 1
    funext a
    apply List.map_congr_left
    intro tail _
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem tuples_length (alphabet : List A) (j : ℕ) : (tuples alphabet j).length=alphabet.length^j := by
  induction j with
  | zero => simp [tuples]
  | succ j ih => simp [tuples,ih,List.length_flatMap,pow_succ,Nat.mul_comm]

end ImpDichotomy.Complexity.FixedTupleMachine
