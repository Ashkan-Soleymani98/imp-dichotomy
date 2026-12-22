import ImpDichotomy.Complexity.MachineRowSpanWitness

/-! # Exact source-row coefficients from the concrete kernel witness machine -/

namespace ImpDichotomy.Complexity.RowSpanWitnessMachine

open Turing Computability MachineComposition LinearAlgebra

theorem lookup_last {m : ℕ} (v : Row (m+1)) :
    IndexedPolynomialMachine.lookupValue (m,RationalRowMachine.canonicalRow v)=RationalCoefficient.ofRat (v (Fin.last m)) := by
  simpa only [Fin.val_last] using RationalRowMachine.lookup_canonicalRow v (Fin.last m)

theorem equation_canonical {n : ℕ} (rows : List (Row n)) (q : Row n) (j : Fin n) :
    equation ((),(j.val,(rows.map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q)))=
      RationalRowMachine.canonicalRow (augmentedRow rows q j) := by
  have hm : (rows.map RationalRowMachine.canonicalRow).map (fun r => columnValue (r,j.val))=
      List.ofFn (fun i : Fin rows.length => RationalCoefficient.ofRat (rows.get i j)) := by
    simp only [List.map_map,Function.comp_def,columnValue,RationalRowMachine.lookup_canonicalRow]
    exact (List.ofFn_getElem_eq_map rows (fun r => RationalCoefficient.ofRat (r j))).symm
  rw [equation,hm,RationalRowMachine.lookup_canonicalRow,NormalizedFractionMachine.neg_eq_ofRat,RationalCoefficient.value_ofRat]
  unfold RationalRowMachine.canonicalRow
  rw [List.ofFn_succ_last]
  simp only [augmentedRow,Fin.snoc_castSucc,Fin.snoc_last]

theorem equations_canonical {n : ℕ} (rows : List (Row n)) (q : Row n) :
    equations (List.replicate n (), (rows.map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))=
      (augmentedRows rows q).map RationalRowMachine.canonicalRow := by
  rw [equations,← List.ofFn_const n (),RationalRowMachine.mapFrom_ofFn]
  simp only [augmentedRows,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simpa only [Nat.zero_add] using equation_canonical rows q j

theorem kernelRowsData_canonical {n : ℕ} (rows : List (Row n)) (q : Row n) :
    kernelRowsData (List.replicate n (), (rows.map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))=
      (kernelRows (augmentedRows rows q)).map RationalRowMachine.canonicalRow := by
  rw [kernelRowsData,equations_canonical]
  have hc : coefficientSlots (List.replicate n (), (rows.map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))=
      List.replicate (rows.length+1) () := by
    simp [coefficientSlots,List.map_map,Function.comp_def,List.replicate_add]
  rw [hc,KernelBasisMachine.spanning_canonical]

theorem chosen_cons (r : RowData) (rs : MatrixData) (j : ℕ) :
    chosen (r::rs,j)=if (IndexedPolynomialMachine.lookupValue (j,r)).numerator≠0 then (true,r) else chosen (rs,j) := by
  by_cases h:(IndexedPolynomialMachine.lookupValue (j,r)).numerator≠0 <;>
    simp [chosen,List.map_cons,FindFirstMachine.select,tagged,h]

theorem chosen_flag_iff (rs : MatrixData) (j : ℕ) :
    (chosen (rs,j)).1=true ↔ ∃ r ∈ rs,(IndexedPolynomialMachine.lookupValue (j,r)).numerator≠0 := by
  induction rs with
  | nil => simp [chosen,FindFirstMachine.select]
  | cons r rs ih =>
    rw [chosen_cons]
    by_cases h:(IndexedPolynomialMachine.lookupValue (j,r)).numerator≠0
    · simp [h]
    · simp [h,ih]

theorem chosen_payload (rs : MatrixData) (j : ℕ) (h : (chosen (rs,j)).1=true) :
    (chosen (rs,j)).2 ∈ rs ∧ (IndexedPolynomialMachine.lookupValue (j,(chosen (rs,j)).2)).numerator≠0 := by
  induction rs with
  | nil => simp [chosen,FindFirstMachine.select] at h
  | cons r rs ih =>
    by_cases hn:(IndexedPolynomialMachine.lookupValue (j,r)).numerator≠0
    · simp only [chosen_cons,if_pos hn]
      exact ⟨List.mem_cons_self,hn⟩
    · rw [chosen_cons,if_neg hn] at h ⊢
      exact ⟨List.mem_cons_of_mem r (ih h).1,(ih h).2⟩

theorem finish_canonical {m : ℕ} (v : Row (m+1)) (flag : Bool) :
    finish ((flag,RationalRowMachine.canonicalRow v),m)=
      (flag,List.ofFn (fun i : Fin m => RationalCoefficient.ofRat (v i.castSucc/v (Fin.last m)))) := by
  rw [finish]
  dsimp only
  rw [lookup_last v]
  have hd : RationalRowMachine.divide (RationalRowMachine.canonicalRow v,RationalCoefficient.ofRat (v (Fin.last m)))=
      List.ofFn (fun i => RationalCoefficient.ofRat (v i/v (Fin.last m))) := by
    rw [RationalRowMachine.divide,RationalRowMachine.canonicalRow,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change NormalizedFractionMachine.div (RationalCoefficient.ofRat (v i),RationalCoefficient.ofRat (v (Fin.last m))) = _
    rw [NormalizedFractionMachine.div_eq_ofRat,RationalCoefficient.value_ofRat,RationalCoefficient.value_ofRat]
  rw [hd,List.ofFn_succ_last,List.take_append]
  simp

theorem solve_flag_iff {n : ℕ} (rows : List (Row n)) (q : Row n) :
    (solve (List.replicate n (), (rows.map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))).1=true ↔ q ∈ rowSpan rows := by
  change (chosen (kernelRowsData _,lastIndex _)).1=true ↔ _
  rw [kernelRowsData_canonical]
  simp only [lastIndex,List.length_map]
  change (chosen ((kernelRows (augmentedRows rows q)).map RationalRowMachine.canonicalRow,rows.length)).1=true ↔ _
  rw [chosen_flag_iff,mem_rowSpan_iff_kernelRow_last]
  constructor
  · rintro ⟨r,hr,hn⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    rw [lookup_last v] at hn
    exact ⟨v,hv,Rat.num_ne_zero.mp hn⟩
  · rintro ⟨v,hv,hn⟩
    refine ⟨RationalRowMachine.canonicalRow v,List.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
    rw [lookup_last v]
    exact Rat.num_ne_zero.mpr hn

theorem solve_sound {n : ℕ} (rows : List (Row n)) (q : Row n)
    (h : (solve (List.replicate n (), (rows.map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))).1=true) :
    ∃ c : Fin rows.length → ℚ,
      solve (List.replicate n (), (rows.map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))=
        (true,List.ofFn (fun i => RationalCoefficient.ofRat (c i))) ∧ rowCombination rows c=q := by
  let data := (List.replicate n (), (rows.map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))
  have hk : kernelRowsData data=(kernelRows (augmentedRows rows q)).map RationalRowMachine.canonicalRow := kernelRowsData_canonical rows q
  have hj : lastIndex data=rows.length := by simp [data,lastIndex]
  have hflag : (chosen (kernelRowsData data,lastIndex data)).1=true := h
  obtain ⟨hmem,hnz⟩ := chosen_payload (kernelRowsData data) (lastIndex data) hflag
  have hmem' : (chosen (kernelRowsData data,lastIndex data)).2 ∈
      (kernelRows (augmentedRows rows q)).map RationalRowMachine.canonicalRow := by
    simpa only [← hk] using hmem
  obtain ⟨v,hv,hraw⟩ := List.mem_map.mp hmem'
  have hc : chosen (kernelRowsData data,lastIndex data)=(true,RationalRowMachine.canonicalRow v) :=
    Prod.ext hflag hraw.symm
  have hn : v (Fin.last rows.length)≠0 := by
    rw [hraw.symm,hj,lookup_last v] at hnz
    exact Rat.num_ne_zero.mp hnz
  have hkernel : v ∈ commonKernel (augmentedRows rows q) := by
    rw [← rowSpan_kernelRows]
    exact row_mem_rowSpan hv
  refine ⟨fun i => v i.castSucc/v (Fin.last rows.length),?_,combination_normalize rows q v hkernel hn⟩
  change finish (chosen (kernelRowsData data,lastIndex data),lastIndex data)=_
  rw [hc,hj,finish_canonical]

theorem solve_spec {n : ℕ} (rows : List (Row n)) (q : Row n) :
    q ∈ rowSpan rows ↔ ∃ c : Fin rows.length → ℚ,
      solve (List.replicate n (), (rows.map RationalRowMachine.canonicalRow,RationalRowMachine.canonicalRow q))=
        (true,List.ofFn (fun i => RationalCoefficient.ofRat (c i))) ∧ rowCombination rows c=q := by
  constructor
  · intro h
    exact solve_sound rows q ((solve_flag_iff rows q).mpr h)
  · rintro ⟨c,_,hc⟩
    exact (mem_rowSpan_iff_combination rows q).mpr ⟨c,hc⟩

end ImpDichotomy.Complexity.RowSpanWitnessMachine
