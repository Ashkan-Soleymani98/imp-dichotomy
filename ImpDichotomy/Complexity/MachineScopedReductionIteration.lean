import ImpDichotomy.Complexity.ScopedReductionStepSize

/-! # Actual mass-fuel iteration of scoped consistency and irreducibility

Fuel is emitted directly from finite domain subset letters, with one final
marker for detecting termination after the last possible strict reduction.
No binary numerical value controls a value-sized loop. All-array retained
state size is constant; the explicit actual smaller-input program supplies
the only nonlocal computational dependency.
-/

namespace ImpDichotomy.Complexity.ScopedReductionIterationMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R k m : ℕ}

abbrev State := ScopedReductionStepMachine.Result (D := D)
abbrev stateEncoding := ScopedReductionStepMachine.resultEncoding (D := D)

noncomputable def advance (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (data : Unit × State (D := D)) : State (D := D) :=
  if data.2.1 || !data.2.2.1 then data.2 else ScopedReductionStepMachine.step (R := R) domain w solve data.2.2.2

noncomputable def advanceComputableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (advance (R := R) domain w solve) := by
  let et := ProductMachine.encoding finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D))
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D))
  have hb := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool et)
  have ht := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool et)
  have hf := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  have hn := MachineComposition.comp hf booleanNotComputableInPolyTime
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hn) ContextBooleanScanMachine.orComputableInPolyTime
  have hr := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  have hstep := MachineComposition.comp hr (ScopedReductionStepMachine.computableInPolyTime (R := R) domain w solve hsolve)
  exact ConditionalMachine.branchComputableInPolyTime _ (stateEncoding (D := D)) ProductMachine.Symbol.separator htest hs hstep

theorem advance_length (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (a : Unit) (state : State (D := D)) :
    ((stateEncoding (D := D)).encode (advance (R := R) domain w solve (a,state))).length=
      ((stateEncoding (D := D)).encode state).length := by
  dsimp only [advance]
  split
  · rfl
  · rw [ScopedReductionStepMachine.step_encoding_length,ScopedReductionStepMachine.result_encoding_length]

theorem fold_length (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (xs : List Unit) (state : State (D := D)) :
    ((stateEncoding (D := D)).encode (FoldMachine.fold (advance (R := R) domain w solve) xs state)).length=
      ((stateEncoding (D := D)).encode state).length := by
  induction xs generalizing state with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,ih,advance_length]

theorem prefixSizeBound (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (stateEncoding (D := D)) (advance (R := R) domain w solve) Polynomial.X := by
  intro xs state before after _
  rw [fold_length,Polynomial.eval_X,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  dsimp only
  omega

noncomputable def roundsComputableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (fun data => FoldMachine.fold (advance (R := R) domain w solve) data.1 data.2) :=
  foldComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D)) (advance (R := R) domain w solve)
    (advanceComputableInPolyTime (R := R) domain w solve hsolve) Polynomial.X (prefixSizeBound (R := R) domain w solve)

def setup (raw : ScopedInstanceMachine.Data (D := D)) : List Unit × State (D := D) :=
  (DomainTableMachine.massMarkers raw.2.1++[()],(false,(true,raw)))

noncomputable def setupComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D))) setup := by
  let eu := FoldMachine.listEncoding (singletonEncoding Unit)
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hm := MachineComposition.comp hd (DomainTableMachine.massMarkersComputableInPolyTime (D := D))
  have hone := constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) eu [()]
  have hmarkers := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hone)
    (FoldMachine.appendComputableInPolyTime (singletonEncoding Unit))
  have hfalse := constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool false
  have htrue := constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool true
  have hstart := fanoutComputableInPolyTime ProductMachine.Symbol.separator hfalse
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator htrue (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hmarkers hstart

noncomputable def run (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) : State (D := D) :=
  FoldMachine.fold (advance (R := R) domain w solve) (setup raw).1 (setup raw).2

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D)) (run (R := R) domain w solve) :=
  MachineComposition.comp setupComputableInPolyTime (roundsComputableInPolyTime (R := R) domain w solve hsolve)

end ImpDichotomy.Complexity.ScopedReductionIterationMachine
