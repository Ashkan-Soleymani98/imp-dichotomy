import ImpDichotomy.Complexity.MachineCrucialRepresentativeQuery
import ImpDichotomy.Complexity.MachineMaintainedLinearRound

/-!
# Source-only encoded size of the actual first-representative query

The maximal loop changes only Boolean flags. Its retained mask length is
therefore bounded by the original finite local-weakening pool even when
the probe/chart input is large. This proof is valid for every raw input
and every supplied program; it does not charge query size to chart size.
-/

namespace ImpDichotomy.Complexity.CrucialRepresentativeSourceSize

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m R : ℕ}

private theorem bool_length (b : Bool) : (finEncodingBoolBool.encode b).length=1 := by cases b <;> rfl

theorem rows_encoded_length_le_mask (mask : CrucialMaskMachine.State (D := D)) :
    ((PartitionEdgeMachine.constraintsEncoding (D := D)).encode (CrucialMaskMachine.rows mask)).length ≤
      ((CrucialMaskMachine.encoding (D := D)).encode mask).length := by
  change (FoldMachine.encodeList (ScopedTableMachine.constraintEncoding (D := D)) (CrucialMaskMachine.rows mask)).length ≤
    (FoldMachine.encodeList (CrucialMaskMachine.elementEncoding (D := D)) mask).length
  induction mask with
  | nil => rfl
  | cons tag mask ih =>
    cases tag with | mk flag clause =>
    cases flag <;>
      simp [CrucialMaskMachine.rows,CrucialMaskMachine.piece,FoldMachine.encodeList_cons,
        CrucialMaskMachine.elementEncoding,ProductMachine.encoding_length,bool_length] at ih ⊢ <;> omega

theorem representative_mask_encoded_length (input : CrucialRepresentativeMachine.Context (D := D)) :
    ((CrucialMaskMachine.encoding (D := D)).encode (CrucialRepresentativeMachine.mask input)).length=
      ((CrucialMaskMachine.encoding (D := D)).encode input.1).length := by
  have hmap (xs : CrucialMaskMachine.State (D := D)) (start : ℕ) :
      (FoldMachine.encodeList (CrucialMaskMachine.elementEncoding (D := D))
        (IndexedContextMapMachine.mapFrom CrucialRepresentativeMachine.entry input start xs)).length=
      (FoldMachine.encodeList (CrucialMaskMachine.elementEncoding (D := D)) xs).length := by
    induction xs generalizing start with
    | nil => rfl
    | cons tag xs ih =>
      simp only [IndexedContextMapMachine.mapFrom,FoldMachine.encodeList_cons,List.length_append,
        List.length_map,List.length_cons]
      rw [ih]
      have htag : ((CrucialMaskMachine.elementEncoding (D := D)).encode
          (CrucialRepresentativeMachine.entry (tag,(start,input)))).length=
          ((CrucialMaskMachine.elementEncoding (D := D)).encode tag).length := by
        simp only [CrucialMaskMachine.elementEncoding,ProductMachine.encoding_length,bool_length,
          CrucialRepresentativeMachine.entry]
      omega
  exact hmap input.1 0

theorem representative_rows_encoded_length_le_mask (input : CrucialRepresentativeMachine.Context (D := D)) :
    ((PartitionEdgeMachine.constraintsEncoding (D := D)).encode (CrucialRepresentativeMachine.rows input)).length ≤
      ((CrucialMaskMachine.encoding (D := D)).encode input.1).length := by
  exact (rows_encoded_length_le_mask _).trans_eq (representative_mask_encoded_length input)

theorem run_mask_encoded_length (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (input : CrucialRoundMachine.Input (D := D)) :
    ((CrucialMaskMachine.encoding (D := D)).encode (CrucialIterationMachine.run solve input).2.2).length=
      ((CrucialMaskMachine.encoding (D := D)).encode input.2).length := by
  have htotal := CrucialIterationMachine.fold_length solve (CrucialIterationMachine.setup input).1
    (CrucialIterationMachine.setup input).2
  change ((CrucialIterationMachine.encoding (D := D)).encode (CrucialIterationMachine.run solve input)).length=
    ((CrucialIterationMachine.encoding (D := D)).encode (input.1,(true,input.2))).length at htotal
  simp only [CrucialIterationMachine.encoding,ProductMachine.encoding_length,
    CrucialRoundMachine.resultEncoding,bool_length,CrucialIterationMachine.run_reference] at htotal
  omega

theorem initial_mask_encoded_length_le (clauses : List (CrucialMaskMachine.Clause (D := D))) :
    ((CrucialMaskMachine.encoding (D := D)).encode (clauses.map (fun c => (true,c)))).length ≤
      3*((PartitionEdgeMachine.constraintsEncoding (D := D)).encode clauses).length := by
  change (FoldMachine.encodeList (CrucialMaskMachine.elementEncoding (D := D))
    (clauses.map (fun c => (true,c)))).length ≤
    3*(FoldMachine.encodeList (ScopedTableMachine.constraintEncoding (D := D)) clauses).length
  induction clauses with
  | nil => rfl
  | cons clause clauses ih =>
    simp only [List.map_cons,FoldMachine.encodeList_cons,
      List.length_append,List.length_map,List.length_cons,CrucialMaskMachine.elementEncoding,
      ProductMachine.encoding_length,bool_length] at ih ⊢
    omega

theorem query_encoded_length_le_source_and_pool (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (probes : List (CrucialFibreCoverageMachine.Probe (D := D)))
    (raw : ScopedInstanceMachine.Data (D := D)) :
    ((ScopedInstanceMachine.encoding (D := D)).encode
      (CrucialRepresentativeMachine.query (CrucialIterationMachine.run solve
        (MaximalCrucialQueryMachine.setup (R := R) w (probes,raw))))).length ≤
      ((ScopedInstanceMachine.encoding (D := D)).encode raw).length+
        3*((PartitionEdgeMachine.constraintsEncoding (D := D)).encode
          (LocalWeakeningMachine.available (R := R) w raw)).length := by
  let state := CrucialIterationMachine.run solve (MaximalCrucialQueryMachine.setup (R := R) w (probes,raw))
  have hrows := representative_rows_encoded_length_le_mask (state.2.2,state.1.2.2.1)
  have hmask := run_mask_encoded_length solve (MaximalCrucialQueryMachine.setup (R := R) w (probes,raw))
  have hinitial := initial_mask_encoded_length_le (LocalWeakeningMachine.available (R := R) w raw)
  have hreference : state.1=(probes,raw) := CrucialIterationMachine.run_reference solve _
  have hbound : ((PartitionEdgeMachine.constraintsEncoding (D := D)).encode
      (CrucialRepresentativeMachine.rows (state.2.2,state.1.2.2.1))).length ≤
      3*((PartitionEdgeMachine.constraintsEncoding (D := D)).encode
        (LocalWeakeningMachine.available (R := R) w raw)).length := by
    apply hrows.trans
    apply le_trans (le_of_eq hmask)
    exact hinitial
  change ((ScopedInstanceMachine.encoding (D := D)).encode (CrucialRepresentativeMachine.query state)).length ≤ _
  simp only [CrucialRepresentativeMachine.query,ScopedInstanceMachine.encoding,IrreducibilityQueryMachine.encoding,
    ProductMachine.encoding_length]
  rw [hreference] at hbound ⊢
  dsimp only at hbound ⊢
  omega

noncomputable def sourceQuerySizePolynomial (w : (Fin m → D) → D) : Polynomial ℕ :=
  let h := LocalWeakeningMachine.availableComputableInPolyTime (R := R) w
  Polynomial.X+3*(Polynomial.X+Polynomial.C (pushBound h.tm)*h.time)

theorem query_encoded_length_le_source (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (probes : List (CrucialFibreCoverageMachine.Probe (D := D)))
    (raw : ScopedInstanceMachine.Data (D := D)) :
    ((ScopedInstanceMachine.encoding (D := D)).encode
      (CrucialRepresentativeMachine.query (CrucialIterationMachine.run solve
        (MaximalCrucialQueryMachine.setup (R := R) w (probes,raw))))).length ≤
      (sourceQuerySizePolynomial (R := R) w).eval ((ScopedInstanceMachine.encoding (D := D)).encode raw).length := by
  let h := LocalWeakeningMachine.availableComputableInPolyTime (R := R) w
  have hout := outputsInTime_length h.tm _ _ _ (h.outputsFun raw)
  simp only [List.length_map] at hout
  have hquery := query_encoded_length_le_source_and_pool (R := R) w solve probes raw
  simp only [sourceQuerySizePolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_ofNat]
  dsimp only [h] at hout
  nlinarith

theorem maintained_query_encoded_length_le_source (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (input : MaintainedEquationChartMachine.Input (D := D)) :
    ((ScopedInstanceMachine.encoding (D := D)).encode
      (MaintainedLinearRoundMachine.query w hm R solve input)).length ≤
      (sourceQuerySizePolynomial (R := R) w).eval ((ScopedInstanceMachine.encoding (D := D)).encode input.2).length :=
  query_encoded_length_le_source (R := R) w solve _ input.2

end ImpDichotomy.Complexity.CrucialRepresentativeSourceSize
