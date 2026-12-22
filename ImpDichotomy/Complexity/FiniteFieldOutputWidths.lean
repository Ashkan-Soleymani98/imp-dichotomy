import ImpDichotomy.Complexity.MachineFiniteFieldBasis

/-! # All-raw point and basis output widths of the actual finite-field program -/

namespace ImpDichotomy.Complexity.FiniteFieldBasisMachine

open FiniteFieldRowMachine FiniteFieldPinMachine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem mapFrom_length {A B C : Type} (f : A×(ℕ×C)→B) (context : C) (xs : List A) (start : ℕ) :
    (IndexedContextMapMachine.mapFrom f context start xs).length=xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih => simp only [IndexedContextMapMachine.mapFrom,List.length_cons,ih]

theorem select_length_le_one (answer : ℕ×(Bool×List F)) : (select answer).length≤1 := by
  unfold select
  split <;> simp only [List.length_nil,List.length_singleton,Nat.zero_le,le_refl]

theorem basis_length_le (data : List Unit×List (RowData F)) : (basis data).length≤data.1.length := by
  have h (xs : List ℕ) : (xs.map (fun j=>candidate (j,data)) |>.flatMap select).length≤xs.length := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      have hs := select_length_le_one (candidate (j,data))
      simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have hi : (UnitVectorMachine.indices data.1).length=data.1.length :=
    mapFrom_length UnitVectorMachine.indexEntry () data.1 0
  exact (h _).trans_eq hi

theorem basis_word_length (data : List Unit×List (RowData F)) (row : ℕ×List F) (hrow : row∈basis data) :
    row.2.length=data.1.length := by
  obtain ⟨answer,ha,hs⟩ := List.mem_flatMap.mp hrow
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  change row∈(if (findSolution (query (j,data))).1 then [(j,(findSolution (query (j,data))).2)] else []) at hs
  split_ifs at hs with hflag
  · have heq := List.mem_singleton.mp hs
    rw [heq]
    exact findSolution_length (query (j,data))
  · cases hs

theorem output_widths (data : List Unit×List (RowData F)) :
    (output data).1.2.length=data.1.length ∧ (output data).2.length≤data.1.length ∧
      ∀row∈(output data).2,row.2.length=data.1.length :=
  ⟨findSolution_length data,basis_length_le data,basis_word_length data⟩

end ImpDichotomy.Complexity.FiniteFieldBasisMachine
