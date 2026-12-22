import ImpDichotomy.Complexity.CrucialRoundCorrectness
import ImpDichotomy.Complexity.MachineListMap

/-!
# Actual mass-bounded maximal-query iteration

The reference and literal class-fibre probes stay on stacks unchanged. Each
accepted round strictly decreases the number of enabled pool entries. Fuel
is one marker per pool entry plus one final marker, not a loop over the
numeric value of an encoded integer. The all-array retained word length is
constant, so the checked generic fold gives a genuine polynomial TM2 bound.
-/

namespace ImpDichotomy.Complexity.CrucialIterationMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev State := CrucialRoundMachine.Reference (D := D)×CrucialRoundMachine.Result (D := D)
def encoding := ProductMachine.encoding (CrucialRoundMachine.referenceEncoding (D := D))
  (CrucialRoundMachine.resultEncoding (D := D))

def advance (solve : ScopedInstanceMachine.Data (D := D)→Bool) (data : Unit×State (D := D)) : State (D := D) :=
  if data.2.2.1 then (data.2.1,CrucialRoundMachine.round solve (data.2.1,data.2.2.2)) else data.2

noncomputable def advanceComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (encoding (D := D)))
      (encoding (D := D)) (advance solve) := by
  let er := CrucialRoundMachine.referenceEncoding (D := D)
  let et := CrucialRoundMachine.resultEncoding (D := D)
  let em := CrucialMaskMachine.encoding (D := D)
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (encoding (D := D))
  have href := MachineComposition.comp hs (productFirstTotalComputableInPolyTime er et)
  have ht := MachineComposition.comp hs (productSecondTotalComputableInPolyTime er et)
  have hflag := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingBoolBool em)
  have hmask := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool em)
  have hround := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator href hmask)
    (CrucialRoundMachine.computableInPolyTime solve hsolve)
  have hnext := fanoutComputableInPolyTime ProductMachine.Symbol.separator href hround
  exact ConditionalMachine.branchComputableInPolyTime _ (encoding (D := D)) ProductMachine.Symbol.separator
    hflag hnext hs

theorem advance_reference (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    (advance solve (a,state)).1=state.1 := by
  dsimp only [advance]
  split <;> rfl

theorem advance_length (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    ((encoding (D := D)).encode (advance solve (a,state))).length=((encoding (D := D)).encode state).length := by
  dsimp only [advance]
  split
  · rw [encoding,ProductMachine.encoding_length,CrucialRoundMachine.round_encoding_length,
      ProductMachine.encoding_length,CrucialRoundMachine.resultEncoding,ProductMachine.encoding_length]
    have hb : (finEncodingBoolBool.encode state.2.1).length=1 := by cases state.2.1 <;> rfl
    dsimp only at *
    omega
  · rfl

theorem fold_length (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    ((encoding (D := D)).encode (FoldMachine.fold (advance solve) xs state)).length=
      ((encoding (D := D)).encode state).length := by
  induction xs generalizing state with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,ih,advance_length]

theorem prefixSizeBound (solve : ScopedInstanceMachine.Data (D := D)→Bool) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (encoding (D := D)) (advance solve) Polynomial.X := by
  intro xs state before after _
  rw [fold_length,Polynomial.eval_X,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  dsimp only
  omega

noncomputable def roundsComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D)))
      (encoding (D := D)) (fun data=>FoldMachine.fold (advance solve) data.1 data.2) :=
  foldComputableInPolyTime (singletonEncoding Unit) (encoding (D := D)) (advance solve)
    (advanceComputableInPolyTime solve hsolve) Polynomial.X (prefixSizeBound solve)

def setup (input : CrucialRoundMachine.Input (D := D)) : List Unit×State (D := D) :=
  (input.2.map (fun _=>())++[()],(input.1,(true,input.2)))

noncomputable def setupComputableInPolyTime :
    TM2ComputableInPolyTime (CrucialRoundMachine.encoding (D := D))
      (FoldMachine.inputEncoding (singletonEncoding Unit) (encoding (D := D))) setup := by
  let er := CrucialRoundMachine.referenceEncoding (D := D)
  let em := CrucialMaskMachine.encoding (D := D)
  let eu := FoldMachine.listEncoding (singletonEncoding Unit)
  have href := productFirstTotalComputableInPolyTime er em
  have hmask := productSecondTotalComputableInPolyTime er em
  have hunit := constantEncodedComputableInPolyTime (CrucialMaskMachine.elementEncoding (D := D))
    (singletonEncoding Unit) ()
  have hmarkers := MachineComposition.comp hmask
    (encodedListMapComputableInPolyTime (CrucialMaskMachine.elementEncoding (D := D)) (singletonEncoding Unit)
      (fun _=>()) hunit)
  have hone := constantEncodedComputableInPolyTime (CrucialRoundMachine.encoding (D := D)) eu [()]
  have hfuel := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmarkers hone)
    (FoldMachine.appendComputableInPolyTime (singletonEncoding Unit))
  have htrue := constantEncodedComputableInPolyTime (CrucialRoundMachine.encoding (D := D)) finEncodingBoolBool true
  have hstart := fanoutComputableInPolyTime ProductMachine.Symbol.separator href
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator htrue hmask)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hfuel hstart

def run (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : CrucialRoundMachine.Input (D := D)) : State (D := D) :=
  FoldMachine.fold (advance solve) (setup input).1 (setup input).2

noncomputable def computableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (CrucialRoundMachine.encoding (D := D)) (encoding (D := D)) (run solve) :=
  MachineComposition.comp setupComputableInPolyTime (roundsComputableInPolyTime solve hsolve)

end ImpDichotomy.Complexity.CrucialIterationMachine
