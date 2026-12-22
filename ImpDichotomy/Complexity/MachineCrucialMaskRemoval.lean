import ImpDichotomy.Complexity.MachineCrucialMasks
import ImpDichotomy.Complexity.MachineListMapIndexedContext

/-!
# Actual equivalent-clause mask deletion

The selected binary index is always disabled. Other enabled rows in its
mutual weakening class are disabled too. Clause payloads, ordering and
the retained encoded word length are unchanged on all raw inputs.
-/

namespace ImpDichotomy.Complexity.CrucialMaskMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev RemoveContext := (ℕ×Clause (D := D))×List (Finset D)
def removeContextEncoding := ProductMachine.encoding
  (ProductMachine.encoding finEncodingNatBool (ScopedTableMachine.constraintEncoding (D := D))) (DomainTableMachine.encoding (D := D))
def removeEntryEncoding := ProductMachine.encoding (elementEncoding (D := D))
  (ProductMachine.encoding finEncodingNatBool (removeContextEncoding (D := D)))

def removeEntry (input : Tagged (D := D)×(ℕ×RemoveContext (D := D))) : Tagged (D := D) :=
  (input.1.1 && !(decide (input.2.1=input.2.2.1.1) ||
    ScopedWeakeningMachine.equivalent (input.1.2,(input.2.2.1.2,input.2.2.2))),input.1.2)

noncomputable def removeEntryComputableInPolyTime :
    TM2ComputableInPolyTime (removeEntryEncoding (D := D)) (elementEncoding (D := D)) removeEntry := by
  let ec := ScopedTableMachine.constraintEncoding (D := D)
  let ed := DomainTableMachine.encoding (D := D)
  let ep := ProductMachine.encoding finEncodingNatBool ec
  let er := removeContextEncoding (D := D)
  let ei := ProductMachine.encoding finEncodingNatBool er
  have hr := productFirstTotalComputableInPolyTime (elementEncoding (D := D)) ei
  have ht := productSecondTotalComputableInPolyTime (elementEncoding (D := D)) ei
  have hflag := MachineComposition.comp hr (productFirstTotalComputableInPolyTime finEncodingBoolBool ec)
  have hrow := MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingBoolBool ec)
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool er)
  have hctx := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool er)
  have htarget := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime ep ed)
  have hdomains := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime ep ed)
  have hindex := MachineComposition.comp htarget (productFirstTotalComputableInPolyTime finEncodingNatBool ec)
  have hclause := MachineComposition.comp htarget (productSecondTotalComputableInPolyTime finEncodingNatBool ec)
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hindex)
    natEqualityComputableInPolyTime
  have hequiv := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrow
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hclause hdomains)) ScopedWeakeningMachine.equivalentComputableInPolyTime
  have hbools := fanoutComputableInPolyTime ProductMachine.Symbol.separator hflag
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator heq hequiv)
  have hkeep := MachineComposition.comp hbools (FinitePredicateMachine.computableInPolyTime
    (ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding finEncodingBoolBool finEncodingBoolBool))
    (fun bits : Bool×(Bool×Bool) => bits.1 && !(bits.2.1 || bits.2.2)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hkeep hrow

def remove (input : State (D := D)×RemoveContext (D := D)) : State (D := D) :=
  IndexedContextMapMachine.mapFrom removeEntry input.2 0 input.1

noncomputable def removeComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (encoding (D := D)) (removeContextEncoding (D := D)))
      (encoding (D := D)) remove :=
  IndexedContextMapMachine.computableInPolyTime (elementEncoding (D := D)) (elementEncoding (D := D))
    (removeContextEncoding (D := D)) removeEntry removeEntryComputableInPolyTime

theorem removeEntry_length (input : Tagged (D := D)×(ℕ×RemoveContext (D := D))) :
    ((elementEncoding (D := D)).encode (removeEntry input)).length=
      ((elementEncoding (D := D)).encode input.1).length := by
  simp only [elementEncoding,ProductMachine.encoding_length]
  rfl

theorem removeFrom_payloads (context : RemoveContext (D := D)) (start : ℕ) (state : State (D := D)) :
    (IndexedContextMapMachine.mapFrom removeEntry context start state).map Prod.snd=state.map Prod.snd := by
  induction state generalizing start with
  | nil => rfl
  | cons row state ih =>
    simp only [IndexedContextMapMachine.mapFrom,List.map_cons,removeEntry,ih]

theorem removeFrom_length (context : RemoveContext (D := D)) (start : ℕ) (state : State (D := D)) :
    ((encoding (D := D)).encode (IndexedContextMapMachine.mapFrom removeEntry context start state)).length=
      ((encoding (D := D)).encode state).length := by
  change (FoldMachine.encodeList (elementEncoding (D := D)) _).length=
    (FoldMachine.encodeList (elementEncoding (D := D)) _).length
  induction state generalizing start with
  | nil => rfl
  | cons row state ih =>
    simp only [IndexedContextMapMachine.mapFrom,FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons,
      removeEntry_length,ih]

theorem remove_payloads (input : State (D := D)×RemoveContext (D := D)) :
    (remove input).map Prod.snd=input.1.map Prod.snd := removeFrom_payloads _ _ _

theorem remove_encoding_length (input : State (D := D)×RemoveContext (D := D)) :
    ((encoding (D := D)).encode (remove input)).length=((encoding (D := D)).encode input.1).length :=
  removeFrom_length _ _ _

end ImpDichotomy.Complexity.CrucialMaskMachine
