import ImpDichotomy.Complexity.PartitionUpdateCorrectness
import ImpDichotomy.Complexity.MachineFold

/-! # Actual bounded partition-growth iteration

Every round scans the current explicit edge list, installs its first eligible
update, and counts the addition. Fuel consists of one unit per initially
absent partition. The all-data execution bound uses only unchanged state-list
length and one extra counter bit per round; no recursive decision is assumed.
-/

namespace ImpDichotomy.Complexity.PartitionPropagationMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}

abbrev Input := List (PartitionUpdateMachine.Edge (D := D)) × PartitionUpdateMachine.State (D := D) (k := k)
abbrev LoopState := List (PartitionUpdateMachine.Edge (D := D)) × (PartitionUpdateMachine.State (D := D) (k := k) × ℕ)
def edgesEncoding := FoldMachine.listEncoding (PartitionUpdateMachine.edgeEncoding (D := D))
def encoding := ProductMachine.encoding (edgesEncoding (D := D)) (PartitionUpdateMachine.stateEncoding (D := D) (k := k))
def resultEncoding := ProductMachine.encoding (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) finEncodingNatBool
def loopEncoding := ProductMachine.encoding (edgesEncoding (D := D)) (resultEncoding (D := D) (k := k))

def step (data : Unit × LoopState (D := D) (k := k)) : LoopState (D := D) (k := k) :=
  let u:=PartitionUpdateMachine.first (data.2.1,data.2.2.1)
  (data.2.1,(PartitionUpdateMachine.apply (data.2.2.1,u),if u.2.isSome then data.2.2.2+1 else data.2.2.2))

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (loopEncoding (D := D) (k := k)))
      (loopEncoding (D := D) (k := k)) step := by
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (loopEncoding (D := D) (k := k))
  have he := MachineComposition.comp hs (productFirstTotalComputableInPolyTime (edgesEncoding (D := D)) (resultEncoding (D := D) (k := k)))
  have ht := MachineComposition.comp hs (productSecondTotalComputableInPolyTime (edgesEncoding (D := D)) (resultEncoding (D := D) (k := k)))
  have hp := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) finEncodingNatBool)
  have hn := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (PartitionUpdateMachine.stateEncoding (D := D) (k := k)) finEncodingNatBool)
  have hu := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hp)
    (PartitionUpdateMachine.firstComputableInPolyTime (D := D) (k := k))
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hu)
    (PartitionUpdateMachine.applyComputableInPolyTime (D := D) (k := k))
  have hsome := MachineComposition.comp (MachineComposition.comp hu
    (productSecondTotalComputableInPolyTime finEncodingNatBool (PartitionUpdateMachine.elementEncoding (D := D) (k := k))))
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false
      (fun u : Option (PartitionUpdateMachine.Code (D := D) (k := k)) => u.isSome))
  have hsucc := MachineComposition.comp hn natSuccessorComputableInPolyTime
  have hcount := ConditionalMachine.branchComputableInPolyTime _ finEncodingNatBool ProductMachine.Symbol.separator hsome hsucc hn
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator he
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnew hcount)

theorem step_length (a : Unit) (state : LoopState (D := D) (k := k)) :
    ((loopEncoding (D := D) (k := k)).encode (step (a,state))).length≤((loopEncoding (D := D) (k := k)).encode state).length+1 := by
  have hp:=PartitionUpdateMachine.apply_length (state.2.1,PartitionUpdateMachine.first (state.1,state.2.1))
  have hs:=ListLengthMachine.successor_length state.2.2
  unfold step
  dsimp only
  split <;> simp only [loopEncoding,resultEncoding,ProductMachine.encoding_length,PartitionUpdateMachine.stateEncoding_length,hp]
  · change _+(_+(encodeNat (state.2.2+1)).length+1)+1≤_+(_+(encodeNat state.2.2).length+1)+1+1
    omega
  · omega

theorem fold_length (xs : List Unit) (state : LoopState (D := D) (k := k)) :
    ((loopEncoding (D := D) (k := k)).encode (FoldMachine.fold step xs state)).length≤
      ((loopEncoding (D := D) (k := k)).encode state).length+xs.length := by
  induction xs generalizing state with
  | nil => simp
  | cons a xs ih =>
    have ht:=ih (step (a,state))
    have hs:=step_length a state
    rw [FoldMachine.fold_cons]
    simp only [List.length_cons]
    omega

theorem prefixSizeBound :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (loopEncoding (D := D) (k := k)) step Polynomial.X := by
  intro xs state before after hxs
  have hf:=fold_length before state
  have hb:=FoldMachine.length_le_encodeList_length (singletonEncoding Unit) before
  have hp : (FoldMachine.encodeList (singletonEncoding Unit) before).length≤(FoldMachine.encodeList (singletonEncoding Unit) xs).length := by
    rw [hxs,FoldMachine.encodeList_append,List.length_append]
    omega
  simp only [Polynomial.eval_X,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  change _≤(FoldMachine.encodeList (singletonEncoding Unit) xs).length+((loopEncoding (D := D) (k := k)).encode state).length+1
  omega

noncomputable def roundsComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (loopEncoding (D := D) (k := k)))
      (loopEncoding (D := D) (k := k)) (fun p => FoldMachine.fold step p.1 p.2) :=
  foldComputableInPolyTime _ _ step stepComputableInPolyTime Polynomial.X prefixSizeBound

def noneMarkers (state : PartitionUpdateMachine.State (D := D) (k := k)) : List Unit :=
  state.flatMap (fun F => if F.isNone then [()] else [])

noncomputable def noneMarkersComputableInPolyTime :
    TM2ComputableInPolyTime (PartitionUpdateMachine.stateEncoding (D := D) (k := k))
      (FoldMachine.listEncoding (singletonEncoding Unit)) noneMarkers :=
  ListFlattenMachine.flatMapComputableInPolyTime (PartitionUpdateMachine.elementEncoding (D := D) (k := k)) (singletonEncoding Unit)
    (fun F => if F.isNone then [()] else [])
    (finiteInputFunctionComputableInPolyTime (FoldMachine.listEncoding (singletonEncoding Unit)) .separator
      (fun F : Option (PartitionUpdateMachine.Code (D := D) (k := k)) => if F.isNone then [()] else []))

def setup (data : Input (D := D) (k := k)) : List Unit × LoopState (D := D) (k := k) :=
  (noneMarkers data.2,(data.1,(data.2,0)))

noncomputable def setupComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D) (k := k))
      (FoldMachine.inputEncoding (singletonEncoding Unit) (loopEncoding (D := D) (k := k))) setup := by
  have he := productFirstTotalComputableInPolyTime (edgesEncoding (D := D)) (PartitionUpdateMachine.stateEncoding (D := D) (k := k))
  have hs := productSecondTotalComputableInPolyTime (edgesEncoding (D := D)) (PartitionUpdateMachine.stateEncoding (D := D) (k := k))
  have hf := MachineComposition.comp hs noneMarkersComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator he
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs
        (constantEncodedComputableInPolyTime (encoding (D := D) (k := k)) finEncodingNatBool 0)))

def stabilize (data : Input (D := D) (k := k)) : PartitionUpdateMachine.State (D := D) (k := k) × ℕ :=
  (FoldMachine.fold step (setup data).1 (setup data).2).2

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D) (k := k)) (resultEncoding (D := D) (k := k)) stabilize :=
  MachineComposition.comp (MachineComposition.comp setupComputableInPolyTime roundsComputableInPolyTime)
    (productSecondTotalComputableInPolyTime (edgesEncoding (D := D)) (resultEncoding (D := D) (k := k)))

end ImpDichotomy.Complexity.PartitionPropagationMachine
