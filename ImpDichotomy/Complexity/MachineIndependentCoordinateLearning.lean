import ImpDichotomy.Complexity.IndependentCoordinateBounds

/-! # A genuine polynomial machine for independent-prefix equation learning

The field and alphabet are fixed. Coordinate lists, independent prefixes,
learned rows and source context are variable stack data. The fold uses a
quadratic source-size bound on retained states, not repeated composition
of generic output-size polynomials.
-/

namespace ImpDichotomy.Complexity.IndependentCoordinateMachine

open Turing Computability MachineComposition

variable {K F C : Type} [Field F] [Fintype F] [DecidableEq F]

theorem fold_encoded_length_le_budget (ek : FinEncoding K) (ec : FinEncoding C) (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (xs : List K) (state : State (K := K) (F := F) (C := C)) (B : ℕ)
    (hB : namesSize ek state.1+namesSize ek xs ≤ B) :
    ((stateEncoding (F := F) ek ec).encode (FoldMachine.fold (advance alphabet solve) xs state)).length ≤
      ((stateEncoding (F := F) ek ec).encode state).length+xs.length*(6*(B+2)) := by
  induction xs generalizing state with
  | nil => simp only [FoldMachine.fold_nil,List.length_nil,Nat.zero_mul,Nat.add_zero,le_refl]
  | cons k xs ih =>
    rw [namesSize_cons] at hB
    have hn := advance_namesSize_le ek alphabet solve (k,state)
    dsimp only at hn
    have hb : namesSize ek (advance alphabet solve (k,state)).1+namesSize ek xs ≤ B := by omega
    have hi := ih (advance alphabet solve (k,state)) hb
    have hs := advance_encoded_length_le ek ec alphabet solve (k,state)
    dsimp only at hs
    have hinc : 6*(namesSize ek state.1+(ek.encode k).length+2) ≤ 6*(B+2) :=
      Nat.mul_le_mul_left 6 (by omega)
    rw [FoldMachine.fold_cons,List.length_cons]
    simp only [Nat.add_mul,Nat.one_mul]
    omega

noncomputable def prefixPolynomial : Polynomial ℕ :=
  Polynomial.X+Polynomial.X*(6*(2*Polynomial.X+2))

theorem prefixSizeBound (ek : FinEncoding K) (ec : FinEncoding C) (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C)) :
    FoldMachine.PrefixSizeBound ek (stateEncoding (F := F) ek ec) (advance alphabet solve) prefixPolynomial := by
  intro xs state before after hsplit
  let N := ((FoldMachine.inputEncoding ek (stateEncoding (F := F) ek ec)).encode (xs,state)).length
  have hN : N=namesSize ek xs+((stateEncoding (F := F) ek ec).encode state).length+1 :=
    ProductMachine.encoding_length _ _ _
  have hstate : ((stateEncoding (F := F) ek ec).encode state).length ≤ N := by omega
  have hnames : namesSize ek state.1 ≤ N := by
    rw [stateEncoding,ProductMachine.encoding_length] at hstate
    change namesSize ek state.1+_+1 ≤ N at hstate
    omega
  have hbefore : namesSize ek before ≤ N := by
    have hall : namesSize ek xs=namesSize ek before+namesSize ek after := by rw [hsplit,namesSize_append]
    omega
  have hcount : before.length ≤ N :=
    (FoldMachine.length_le_encodeList_length ek before).trans hbefore
  have hf := fold_encoded_length_le_budget ek ec alphabet solve before state (2*N) (by omega)
  have hmul := Nat.mul_le_mul_right (6*(2*N+2)) hcount
  simp only [prefixPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  exact hf.trans (Nat.add_le_add hstate hmul)

noncomputable def foldComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek) ec)
      finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding ek (stateEncoding (F := F) ek ec))
      (stateEncoding (F := F) ek ec) (fun data=>FoldMachine.fold (advance alphabet solve) data.1 data.2) :=
  Complexity.foldComputableInPolyTime ek (stateEncoding (F := F) ek ec) (advance alphabet solve)
    (advanceComputableInPolyTime ek ec alphabet solve hsolve) prefixPolynomial
    (prefixSizeBound ek ec alphabet solve)

def setup (data : List K×C) : List K×State (K := K) (F := F) (C := C) := (data.1,([],([],data.2)))

noncomputable def setupComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ek) ec)
      (FoldMachine.inputEncoding ek (stateEncoding (F := F) ek ec)) setup := by
  let en := FoldMachine.listEncoding ek
  let er := FoldMachine.listEncoding (rowEncoding (F := F) ek)
  let ei := ProductMachine.encoding en ec
  have hn := productFirstTotalComputableInPolyTime en ec
  have hc := productSecondTotalComputableInPolyTime en ec
  have hnil := constantEncodedComputableInPolyTime ei en ([] : List K)
  have hrows := constantEncodedComputableInPolyTime ei er ([] : List (Row (K := K) (F := F)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hn
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hnil
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows hc))

def run (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : List K×C) : State (K := K) (F := F) (C := C) :=
  FoldMachine.fold (advance alphabet solve) data.1 ([],([],data.2))

noncomputable def computableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek) ec)
      finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ek) ec)
      (stateEncoding (F := F) ek ec) (run alphabet solve) :=
  MachineComposition.comp (setupComputableInPolyTime ek ec) (foldComputableInPolyTime ek ec alphabet solve hsolve)

def checkedRun (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (data : List K×C) : Bool×State (K := K) (F := F) (C := C) :=
  (solve ([],data.2),if solve ([],data.2) then run alphabet solve data else ([],([],data.2)))

noncomputable def checkedRunComputableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (alphabet : List F) (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C))
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek) ec)
      finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ek) ec)
      (ProductMachine.encoding finEncodingBoolBool (stateEncoding (F := F) ek ec)) (checkedRun alphabet solve) := by
  let en := FoldMachine.listEncoding ek
  let ei := ProductMachine.encoding en ec
  have hc := productSecondTotalComputableInPolyTime en ec
  have hpins := constantEncodedComputableInPolyTime ei (CoordinateProjectionQueryMachine.pinsEncoding (F := F) ek)
    ([] : List (K×F))
  have hflag := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hpins hc) hsolve
  have hnames := constantEncodedComputableInPolyTime ei en ([] : List K)
  have hrows := constantEncodedComputableInPolyTime ei (FoldMachine.listEncoding (rowEncoding (F := F) ek))
    ([] : List (Row (K := K) (F := F)))
  have hempty := fanoutComputableInPolyTime ProductMachine.Symbol.separator hnames
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows hc)
  have hstate := ConditionalMachine.branchComputableInPolyTime ei _ ProductMachine.Symbol.separator hflag
    (computableInPolyTime ek ec alphabet solve hsolve) hempty
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hflag hstate

theorem checkedRun_empty_names (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C)) (context : C) :
    checkedRun alphabet solve ([],context)=(solve ([],context),([],([],context))) := by
  unfold checkedRun
  split <;> rfl

theorem run_counts (alphabet : List F)
    (solve : IndependentProjectionLearningMachine.Solve (K := K) (F := F) (C := C)) (data : List K×C) :
    (run alphabet solve data).1.length+(run alphabet solve data).2.1.length=data.1.length := by
  have hf (xs : List K) (state : State (K := K) (F := F) (C := C)) :
      (FoldMachine.fold (advance alphabet solve) xs state).1.length+
        (FoldMachine.fold (advance alphabet solve) xs state).2.1.length=
        state.1.length+state.2.1.length+xs.length := by
    induction xs generalizing state with
    | nil => simp only [FoldMachine.fold_nil,List.length_nil,Nat.add_zero]
    | cons k xs ih =>
      rw [FoldMachine.fold_cons,ih,advance_counts,List.length_cons]
      dsimp only
      omega
  simpa only [run,List.length_nil,Nat.zero_add] using hf data.1 ([],([],data.2))

end ImpDichotomy.Complexity.IndependentCoordinateMachine
