import ImpDichotomy.Complexity.MachineCoordinateProjectionQueries
import ImpDichotomy.Complexity.AffineLearningFunctionCorrectness
import ImpDichotomy.CSP.FullPrimeProjectionLearning
import ImpDichotomy.Complexity.MachineContextBooleanScans

/-! # Actual zero-prefix test and full-projection equation learner

The target coordinate is first, followed by the current independent
coordinates. Each zero-prefix test and each perturbed-vector query is
written as an actual partial pin list for the caller's checked program.
-/

namespace ImpDichotomy.Complexity.IndependentProjectionLearningMachine

open Turing Computability MachineComposition

variable {K F C : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Context := List K×C
abbrev Solve := List (K×F)×C→Bool
abbrev encoding (ek : FinEncoding K) (ec : FinEncoding C) :=
  CoordinateProjectionQueryMachine.contextEncoding ek ec

def testVector (data : F×Context (K := K) (C := C)) : List F :=
  ListUpdateMachine.update (data.2.1.map (fun _=>0),(0,data.1))

noncomputable def testVectorComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding F) (encoding ek ec))
      (CoordinateProjectionQueryMachine.valuesEncoding (F := F)) testVector := by
  have hz := productFirstTotalComputableInPolyTime (singletonEncoding F) (encoding ek ec)
  have ht := productSecondTotalComputableInPolyTime (singletonEncoding F) (encoding ek ec)
  have hn := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (CoordinateProjectionQueryMachine.namesEncoding ek) ec)
  have hzero := MachineComposition.comp hn
    (encodedListMapComputableInPolyTime ek (singletonEncoding F) (fun _=>0)
      (constantEncodedComputableInPolyTime ek (singletonEncoding F) (0 : F)))
  have hi := constantEncodedComputableInPolyTime
    (ProductMachine.encoding (singletonEncoding F) (encoding ek ec)) finEncodingNatBool 0
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hzero
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hz))
    (ListUpdateMachine.computableInPolyTime (singletonEncoding F))

def test (solve : Solve (K := K) (F := F) (C := C)) (data : F×Context (K := K) (C := C)) : Bool :=
  CoordinateProjectionQueryMachine.query solve (testVector data,data.2)

noncomputable def testComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (solve : Solve (K := K) (F := F) (C := C))
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek) ec)
      finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding F) (encoding ek ec))
      finEncodingBoolBool (test solve) :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (testVectorComputableInPolyTime ek ec)
    (productSecondTotalComputableInPolyTime (singletonEncoding F) (encoding ek ec)))
    (CoordinateProjectionQueryMachine.computableInPolyTime ek ec solve hsolve)

def zeroFiberFull (alphabet : List F) (solve : Solve (K := K) (F := F) (C := C))
    (data : Context (K := K) (C := C)) : Bool := alphabet.all (fun z=>test solve (z,data))

noncomputable def zeroFiberFullComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (alphabet : List F) (solve : Solve (K := K) (F := F) (C := C))
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek) ec)
      finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding ek ec) finEncodingBoolBool (zeroFiberFull alphabet solve) := by
  have ha := constantEncodedComputableInPolyTime (encoding ek ec)
    (CoordinateProjectionQueryMachine.valuesEncoding (F := F)) alphabet
  simpa only [zeroFiberFull,Function.comp_def] using MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
    (idComputableInPolyTime (encoding ek ec)))
    (ContextBooleanScanMachine.allComputableInPolyTime (singletonEncoding F) (encoding ek ec)
      (test solve) (testComputableInPolyTime ek ec solve hsolve))

def declarations (data : Context (K := K) (C := C)) : List Unit := data.1.map (fun _=>())

def learned (alphabet : List F) (solve : Solve (K := K) (F := F) (C := C))
    (data : Context (K := K) (C := C)) : List F×(List F×F) :=
  AffineLearningMachine.fullEquation alphabet (CoordinateProjectionQueryMachine.query solve) (declarations data,data)

noncomputable def learnedComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (alphabet : List F) (solve : Solve (K := K) (F := F) (C := C))
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek) ec)
      finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (encoding ek ec) (AnchoredAffineLearningMachine.equationEncoding (F := F))
      (learned alphabet solve) := by
  have hn := productFirstTotalComputableInPolyTime (CoordinateProjectionQueryMachine.namesEncoding ek) ec
  have hd := MachineComposition.comp hn (encodedListMapComputableInPolyTime ek (singletonEncoding Unit)
    (fun _=>()) (constantEncodedComputableInPolyTime ek (singletonEncoding Unit) ()))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd
    (idComputableInPolyTime (encoding ek ec)))
    (AffineLearningMachine.computableInPolyTime (encoding ek ec) alphabet
      (CoordinateProjectionQueryMachine.query solve)
      (CoordinateProjectionQueryMachine.computableInPolyTime ek ec solve hsolve))

theorem testVector_ofFn {n : ℕ} (names : Fin (n+1)→K) (context : C) (z : F) :
    testVector (z,(List.ofFn names,context))=List.ofFn (Fin.cons z (0 : Fin n→F)) := by
  rw [testVector,List.map_ofFn]
  change ListUpdateMachine.update (List.ofFn (0 : Fin (n+1)→F),(0,z))=_
  rw [ListUpdateMachine.update_ofFn]
  apply congrArg List.ofFn
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · simp
  · simp

theorem zeroFiberFull_ofFn {n : ℕ} (alphabet : List F)
    (solve : Solve (K := K) (F := F) (C := C)) (names : Fin (n+1)→K) (context : C) :
    zeroFiberFull alphabet solve (List.ofFn names,context)=
      alphabet.all (fun z : F=>solve (List.ofFn (fun j=>(names j,(Fin.cons z (0 : Fin n→F) : Fin (n+1)→F) j)),context)) := by
  unfold zeroFiberFull
  apply congrArg (fun f : F→Bool => alphabet.all f)
  funext z
  rw [test,testVector_ofFn,CoordinateProjectionQueryMachine.query_ofFn]

theorem learned_ofFn {n : ℕ} (alphabet : List F)
    (solve : Solve (K := K) (F := F) (C := C)) (names : Fin n→K) (context : C) :
    AnchoredAffineLearningMachine.decodeEquation n (learned alphabet solve (List.ofFn names,context))=
      (CSP.AffineLearning.learnEquation alphabet
        (fun values=>solve (List.ofFn (fun j=>(names j,values j)),context))).1 := by
  unfold learned
  have hd : declarations (List.ofFn names,context)=List.replicate n () := by
    simp only [declarations,List.map_ofFn,Function.comp_def,List.ofFn_const]
  rw [hd]
  exact AffineLearningMachine.decode_fullEquation_replicate alphabet _ _ _
    (fun values=>CoordinateProjectionQueryMachine.query_ofFn solve names values context)

end ImpDichotomy.Complexity.IndependentProjectionLearningMachine
