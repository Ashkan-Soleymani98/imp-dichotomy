import ImpDichotomy.Complexity.FiniteFieldBasisQueries

/-! # Independent kernel directions and exact affine-span output semantics -/

namespace ImpDichotomy.Complexity.FiniteFieldBasisMachine

open Algorithm FiniteFieldRowMachine FiniteFieldPinMachine CSP.FiniteFieldColumnElimination
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

noncomputable def selectedIndices (rows : List (Equation F n)) : List (Fin n) :=
  (List.finRange n).filter (fun j => (answer rows j).1)

@[simp]
theorem mem_selectedIndices (rows : List (Equation F n)) (j : Fin n) :
    j∈selectedIndices rows ↔ j∈selected rows := by
  simp only [selectedIndices,List.mem_filter,List.mem_finRange,true_and,mem_selected]

theorem selectedIndices_nodup (rows : List (Equation F n)) : (selectedIndices rows).Nodup :=
  (List.nodup_finRange n).filter _

theorem candidate_canonical (rows : List (Equation F n)) (j : Fin n) :
    candidate (j.val,(List.replicate n (),rows.map canonical))=(j.val,answer rows j) := by
  rw [candidate,query_canonical]
  rfl

theorem basis_canonical (rows : List (Equation F n)) :
    basis (List.replicate n (),rows.map canonical)=
      (selectedIndices rows).map (fun j => (j.val,List.ofFn (direction rows j))) := by
  have hl (xs : List (Fin n)) :
      (xs.map (fun j => candidate (j.val,(List.replicate n (),rows.map canonical)))).flatMap select=
        (xs.filter (fun j => (answer rows j).1)).map (fun j => (j.val,List.ofFn (direction rows j))) := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      rw [List.map_cons,List.flatMap_cons,candidate_canonical]
      cases hj : (answer rows j).1
      · simp only [select,hj,Bool.false_eq_true,if_false,List.nil_append,List.filter_cons]
        exact ih
      · have hvec := (direction_spec rows j ((mem_selected rows j).mpr hj)).2.2.2
        simp only [select,hj,if_true,List.filter_cons,List.map_cons]
        rw [hvec]
        simpa only [List.singleton_append] using congrArg (List.cons (j.val,List.ofFn (direction rows j))) ih
  rw [basis,UnitVectorMachine.indices_replicate,List.map_map]
  exact hl (List.finRange n)

theorem basis_linear_spec (rows : List (Equation F n)) :
    LinearIndependent F (fun i : Fin (selectedIndices rows).length => direction rows ((selectedIndices rows).get i)) ∧
      Submodule.span F (Set.range (fun i : Fin (selectedIndices rows).length =>
        direction rows ((selectedIndices rows).get i)))=kernel rows ∧
      (selectedIndices rows).length≤n :=
  CSP.LeadingKernelBasis.list_spec (kernel rows) (selected rows) (direction rows) (selectedIndices rows)
    (selectedIndices_nodup rows) (mem_selectedIndices rows)
    (fun j hj => (direction_spec rows j hj).1)
    (fun j hj => (direction_spec rows j hj).2.2.1)
    (fun j hj => (direction_spec rows j hj).2.1)
    (selected_of_leading rows)

theorem solution_iff_sub_kernel (rows : List (Equation F n)) (x : Fin n → F)
    (hx : ∀ r∈rows,Holds r x) (y : Fin n → F) :
    y∈solutionSet rows ↔ y-x∈kernel rows := by
  rw [mem_kernel]
  have hsum (r : Equation F n) : (∑ i,r.2 i*(y-x) i)=(∑ i,r.2 i*y i)-(∑ i,r.2 i*x i) := by
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  constructor
  · intro hy r hr
    change (∑ i,r.2 i*(y-x) i)=0
    rw [hsum,hy r hr,hx r hr,sub_self]
  · intro hy r hr
    have h:=hy r hr
    change (∑ i,r.2 i*(y-x) i)=0 at h
    rw [hsum,hx r hr,sub_eq_zero] at h
    exact h

theorem solutionSet_eq_affine_span (rows : List (Equation F n)) (x : Fin n → F)
    (hx : ∀ r∈rows,Holds r x) :
    solutionSet rows={y | y-x∈Submodule.span F (Set.range (fun i : Fin (selectedIndices rows).length =>
      direction rows ((selectedIndices rows).get i)))} := by
  ext y
  rw [(basis_linear_spec rows).2.1]
  exact solution_iff_sub_kernel rows x hx y

/-- The real output consists of one affine point and at most `n` independent
homogeneous directions spanning every difference of solutions. -/
theorem output_spec (rows : List (Equation F n)) :
    (output (List.replicate n (),rows.map canonical)).2=
      (selectedIndices rows).map (fun j => (j.val,List.ofFn (direction rows j))) ∧
    LinearIndependent F (fun i : Fin (selectedIndices rows).length => direction rows ((selectedIndices rows).get i)) ∧
    (selectedIndices rows).length≤n ∧
    ((output (List.replicate n (),rows.map canonical)).1.1=true ↔ Satisfiable rows) ∧
    ((output (List.replicate n (),rows.map canonical)).1.1=true →
      ∃ x : Fin n → F,(output (List.replicate n (),rows.map canonical)).1=(true,List.ofFn x) ∧
        solutionSet rows={y | y-x∈Submodule.span F (Set.range (fun i : Fin (selectedIndices rows).length =>
          direction rows ((selectedIndices rows).get i)))}) := by
  refine ⟨basis_canonical rows,(basis_linear_spec rows).1,(basis_linear_spec rows).2.2,
    findSolution_eq_true_iff rows,?_⟩
  intro h
  obtain ⟨x,hx,he⟩:=findSolution_spec rows h
  exact ⟨x,he,solutionSet_eq_affine_span rows x hx⟩

end ImpDichotomy.Complexity.FiniteFieldBasisMachine
