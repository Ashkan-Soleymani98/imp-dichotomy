import ImpDichotomy.Complexity.MachineRowSpan
import ImpDichotomy.Complexity.MachineListMapContext
import ImpDichotomy.Complexity.MachineListOperations
import ImpDichotomy.Complexity.MachineConditional
import ImpDichotomy.Algorithm.EvaluationListPruning

/-! # A genuine generic Gaussian greedy point-basis compiler

The feature evaluator is supplied by an actual finite TM2 certificate. All
retained objects are original input objects, so the encoded accumulator-size
bound is conserved on every raw input independently of the feature values.
-/

namespace ImpDichotomy.Complexity.GreedyBasisMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra

variable {A C : Type}

def stateEncoding (ea : FinEncoding A) (ec : FinEncoding C) : FinEncoding (List A × C) :=
  ProductMachine.encoding (FoldMachine.listEncoding ea) ec

def evaluateRows (f : A × C → List RationalCoefficient) (pair : List A × C) : List (List RationalCoefficient) :=
  pair.1.map (fun a => f (a,pair.2))

noncomputable def evaluateRowsComputableInPolyTime (ea : FinEncoding A) (ec : FinEncoding C)
    (f : A × C → List RationalCoefficient) (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea ec) RationalRowMachine.encoding f) :
    TM2ComputableInPolyTime (stateEncoding ea ec) RowReductionMachine.encoding (evaluateRows f) :=
  encodedListMapWithContextComputableInPolyTime ea RationalRowMachine.encoding ec f hf

def isInSpan (f : A × C → List RationalCoefficient) (pair : A × (List A × C)) : Bool :=
  RowSpanMachine.check (evaluateRows f pair.2,f (pair.1,pair.2.2))

noncomputable def isInSpanComputableInPolyTime (ea : FinEncoding A) (ec : FinEncoding C)
    (f : A × C → List RationalCoefficient) (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea ec) RationalRowMachine.encoding f) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (stateEncoding ea ec)) finEncodingBoolBool (isInSpan f) := by
  have ha := productFirstTotalComputableInPolyTime ea (stateEncoding ea ec)
  have hs := productSecondTotalComputableInPolyTime ea (stateEncoding ea ec)
  have hc := MachineComposition.comp hs (productSecondTotalComputableInPolyTime (FoldMachine.listEncoding ea) ec)
  have hm := MachineComposition.comp hs (evaluateRowsComputableInPolyTime ea ec f hf)
  have hv := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hc) hf
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hv) RowSpanMachine.computableInPolyTime

def step (f : A × C → List RationalCoefficient) (pair : A × (List A × C)) : List A × C :=
  if isInSpan f pair then pair.2 else (pair.1::pair.2.1,pair.2.2)

noncomputable def stepComputableInPolyTime (ea : FinEncoding A) (ec : FinEncoding C)
    (f : A × C → List RationalCoefficient) (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea ec) RationalRowMachine.encoding f) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (stateEncoding ea ec)) (stateEncoding ea ec) (step f) := by
  let es := stateEncoding ea ec
  let ei := ProductMachine.encoding ea es
  have ha := productFirstTotalComputableInPolyTime ea es
  have hs := productSecondTotalComputableInPolyTime ea es
  have hl := MachineComposition.comp hs (productFirstTotalComputableInPolyTime (FoldMachine.listEncoding ea) ec)
  have hc := MachineComposition.comp hs (productSecondTotalComputableInPolyTime (FoldMachine.listEncoding ea) ec)
  have hsingle := MachineComposition.comp ha (FoldMachine.singletonComputableInPolyTime ea)
  have hlist := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hsingle hl)
    (FoldMachine.appendComputableInPolyTime ea)
  have hnew := fanoutComputableInPolyTime ProductMachine.Symbol.separator hlist hc
  simpa only [step,List.singleton_append] using ConditionalMachine.branchComputableInPolyTime ei es .separator
    (isInSpanComputableInPolyTime ea ec f hf) hs hnew

theorem step_length (ea : FinEncoding A) (ec : FinEncoding C) (f : A × C → List RationalCoefficient) (a : A) (s : List A × C) :
    ((stateEncoding ea ec).encode (step f (a,s))).length≤((stateEncoding ea ec).encode s).length+(ea.encode a).length+1 := by
  unfold step
  dsimp only
  split
  · omega
  · simp only [stateEncoding,ProductMachine.encoding_length,FoldMachine.listEncoding,FoldMachine.encodeList_cons,
      List.length_append,List.length_map,List.length_cons]
    omega

theorem fold_length (ea : FinEncoding A) (ec : FinEncoding C) (f : A × C → List RationalCoefficient) (xs : List A) (s : List A × C) :
    ((stateEncoding ea ec).encode (FoldMachine.fold (step f) xs s)).length≤
      ((stateEncoding ea ec).encode s).length+(FoldMachine.encodeList ea xs).length := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    have ht:=ih (step f (a,s))
    have hs:=step_length ea ec f a s
    rw [FoldMachine.fold_cons]
    simp only [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons]
    omega

theorem prefixSizeBound (ea : FinEncoding A) (ec : FinEncoding C) (f : A × C → List RationalCoefficient) :
    FoldMachine.PrefixSizeBound ea (stateEncoding ea ec) (step f) Polynomial.X := by
  intro xs s before after hxs
  have h:=fold_length ea ec f before s
  have hp : (FoldMachine.encodeList ea before).length≤(FoldMachine.encodeList ea xs).length := by
    rw [hxs,FoldMachine.encodeList_append,List.length_append]
    omega
  simp only [Polynomial.eval_X,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  change _≤(FoldMachine.encodeList ea xs).length+((stateEncoding ea ec).encode s).length+1
  omega

def prune (f : A × C → List RationalCoefficient) (pair : List A × C) : List A :=
  (FoldMachine.fold (step f) pair.1 ([],pair.2)).1

noncomputable def computableInPolyTime (ea : FinEncoding A) (ec : FinEncoding C)
    (f : A × C → List RationalCoefficient) (hf : TM2ComputableInPolyTime (ProductMachine.encoding ea ec) RationalRowMachine.encoding f) :
    TM2ComputableInPolyTime (stateEncoding ea ec) (FoldMachine.listEncoding ea) (prune f) := by
  let ei:=stateEncoding ea ec
  have hi:=productFirstTotalComputableInPolyTime (FoldMachine.listEncoding ea) ec
  have hc:=productSecondTotalComputableInPolyTime (FoldMachine.listEncoding ea) ec
  have he:=constantEncodedComputableInPolyTime ei (FoldMachine.listEncoding ea) []
  have hs:=fanoutComputableInPolyTime ProductMachine.Symbol.separator he hc
  have hfold:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hs)
    (foldComputableInPolyTime ea ei (step f) (stepComputableInPolyTime ea ec f hf) Polynomial.X (prefixSizeBound ea ec f))
  exact MachineComposition.comp hfold (productFirstTotalComputableInPolyTime (FoldMachine.listEncoding ea) ec)

theorem isInSpan_canonical {N : ℕ} (f : A × C → List RationalCoefficient) (ctx : C) (eval : A → Row N)
    (hmatch : ∀ a,f (a,ctx)=RationalRowMachine.canonicalRow (eval a)) (selected : List A) (a : A) :
    isInSpan f (a,(selected,ctx))=rowSpanCheck (selected.map eval) (eval a) := by
  have hm : evaluateRows f (selected,ctx)=(selected.map eval).map RationalRowMachine.canonicalRow := by
    simp only [evaluateRows,List.map_map,Function.comp_def,hmatch]
  rw [isInSpan,hm,hmatch,RowSpanMachine.check_canonical]

theorem fold_canonical {N : ℕ} (f : A × C → List RationalCoefficient) (ctx : C) (eval : A → Row N)
    (hmatch : ∀ a,f (a,ctx)=RationalRowMachine.canonicalRow (eval a)) (items selected : List A) :
    FoldMachine.fold (step f) items (selected,ctx)=(items.foldl (evaluationPruneStep eval) selected,ctx) := by
  induction items generalizing selected with
  | nil => rfl
  | cons a items ih =>
    rw [FoldMachine.fold_cons,step,isInSpan_canonical f ctx eval hmatch,List.foldl_cons,evaluationPruneStep]
    split <;> exact ih _

theorem prune_canonical {N : ℕ} (f : A × C → List RationalCoefficient) (ctx : C) (eval : A → Row N)
    (hmatch : ∀ a,f (a,ctx)=RationalRowMachine.canonicalRow (eval a)) (items : List A) :
    prune f (items,ctx)=evaluationPrune eval items := by
  rw [prune,fold_canonical f ctx eval hmatch]
  rfl

end ImpDichotomy.Complexity.GreedyBasisMachine
