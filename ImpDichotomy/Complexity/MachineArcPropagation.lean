import ImpDichotomy.Complexity.MachineArcPass
import ImpDichotomy.Complexity.MachineFold
import ImpDichotomy.Complexity.MachineListLength

/-! # Genuine arc-consistency iteration and changing-pass counts

The source domain cardinalities generate the explicit fuel word. Every
iteration runs the actual simultaneous filter and increments a binary
counter exactly when the total mass changes. Prefix domains retain their
list length and the counter gains at most one bit per explicit iteration.
-/

namespace ImpDichotomy.Complexity.ArcPropagationMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev State := ArcPassMachine.Constraints × (List (Finset D) × ℕ)
def stateEncoding := ProductMachine.encoding ArcPassMachine.constraintsEncoding
  (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) finEncodingNatBool)
def resultEncoding := ProductMachine.encoding (DomainTableMachine.encoding (D := D)) finEncodingNatBool

noncomputable def step (Γ : Language D) (pair : Unit × State (D := D)) : State (D := D) :=
  let newDomains:=ArcPassMachine.pass Γ (pair.2.1,pair.2.2.1)
  (pair.2.1,(newDomains,if DomainTableMachine.mass newDomains=DomainTableMachine.mass pair.2.2.1 then pair.2.2.2 else pair.2.2.2+1))

noncomputable def stepComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (step Γ) := by
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D))
  have hc := MachineComposition.comp hs (productFirstTotalComputableInPolyTime ArcPassMachine.constraintsEncoding (resultEncoding (D := D)))
  have hrest := MachineComposition.comp hs (productSecondTotalComputableInPolyTime ArcPassMachine.constraintsEncoding (resultEncoding (D := D)))
  have hd := MachineComposition.comp hrest (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) finEncodingNatBool)
  have hn := MachineComposition.comp hrest (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) finEncodingNatBool)
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd) (ArcPassMachine.computableInPolyTime Γ)
  have hmassold := MachineComposition.comp hd (DomainTableMachine.massComputableInPolyTime (D := D))
  have hmassnew := MachineComposition.comp hnew (DomainTableMachine.massComputableInPolyTime (D := D))
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmassnew hmassold) natEqualityComputableInPolyTime
  have hsucc := MachineComposition.comp hn natSuccessorComputableInPolyTime
  have hcount := ConditionalMachine.branchComputableInPolyTime _ finEncodingNatBool ProductMachine.Symbol.separator heq hn hsucc
  have h := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnew hcount)
  simpa only [Function.comp_def,step,decide_eq_true_eq] using h

theorem step_length (Γ : Language D) (a : Unit) (state : State (D := D)) :
    ((stateEncoding (D := D)).encode (step Γ (a,state))).length≤((stateEncoding (D := D)).encode state).length+1 := by
  have hp := ArcPassMachine.pass_length Γ (state.1,state.2.1)
  have hs := ListLengthMachine.successor_length state.2.2
  unfold step
  dsimp only
  split <;> simp only [stateEncoding,ProductMachine.encoding_length,DomainTableMachine.encoding_length,hp]
  · omega
  · change _+(_+(encodeNat (state.2.2+1)).length+1)+1≤_+(_+(encodeNat state.2.2).length+1)+1+1
    omega

theorem fold_length (Γ : Language D) (xs : List Unit) (state : State (D := D)) :
    ((stateEncoding (D := D)).encode (FoldMachine.fold (step Γ) xs state)).length≤
      ((stateEncoding (D := D)).encode state).length+xs.length := by
  induction xs generalizing state with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (step Γ (a,state))
    have hs := step_length Γ a state
    rw [FoldMachine.fold_cons]
    simp only [List.length_cons]
    omega

theorem prefixSizeBound (Γ : Language D) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (stateEncoding (D := D)) (step Γ) Polynomial.X := by
  intro xs state before after hxs
  have hf := fold_length Γ before state
  have hb := FoldMachine.length_le_encodeList_length (singletonEncoding Unit) before
  have hp : (FoldMachine.encodeList (singletonEncoding Unit) before).length≤(FoldMachine.encodeList (singletonEncoding Unit) xs).length := by
    rw [hxs,FoldMachine.encodeList_append,List.length_append]
    omega
  simp only [Polynomial.eval_X,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  change _≤(FoldMachine.encodeList (singletonEncoding Unit) xs).length+((stateEncoding (D := D)).encode state).length+1
  omega

noncomputable def roundsComputableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (fun pair => FoldMachine.fold (step Γ) pair.1 pair.2) :=
  foldComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D)) (step Γ)
    (stepComputableInPolyTime Γ) Polynomial.X (prefixSizeBound Γ)

def setup (input : ArcPassMachine.Context (D := D)) : List Unit × State (D := D) :=
  (DomainTableMachine.massMarkers input.2,(input.1,(input.2,0)))

noncomputable def setupComputableInPolyTime :
    TM2ComputableInPolyTime (ArcPassMachine.encoding (D := D))
      (FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D))) setup := by
  have hc := productFirstTotalComputableInPolyTime ArcPassMachine.constraintsEncoding (DomainTableMachine.encoding (D := D))
  have hd := productSecondTotalComputableInPolyTime ArcPassMachine.constraintsEncoding (DomainTableMachine.encoding (D := D))
  have hm := MachineComposition.comp hd (DomainTableMachine.massMarkersComputableInPolyTime (D := D))
  have hz := constantEncodedComputableInPolyTime (ArcPassMachine.encoding (D := D)) finEncodingNatBool 0
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hz)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hs

noncomputable def stabilize (Γ : Language D) (input : ArcPassMachine.Context (D := D)) : List (Finset D) × ℕ :=
  (FoldMachine.fold (step Γ) (setup input).1 (setup input).2).2

noncomputable def computableInPolyTime (Γ : Language D) :
    TM2ComputableInPolyTime (ArcPassMachine.encoding (D := D)) (resultEncoding (D := D)) (stabilize Γ) :=
  MachineComposition.comp (MachineComposition.comp setupComputableInPolyTime (roundsComputableInPolyTime Γ))
    (productSecondTotalComputableInPolyTime ArcPassMachine.constraintsEncoding (resultEncoding (D := D)))

end ImpDichotomy.Complexity.ArcPropagationMachine
