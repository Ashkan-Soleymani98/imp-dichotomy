import ImpDichotomy.Complexity.MachinePrimeSparseMatrix

/-! # Exact sparse prime-field equations and their actual dense Gaussian input -/

namespace ImpDichotomy.Complexity.PrimeSparseMatrixMachine

open IndexedPrimeEquationMachine CSP.FiniteFieldColumnElimination
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]

def vectorEquation (columns : List ℕ) (e : Equation) :
    CSP.FiniteFieldColumnElimination.Equation (ZMod p) columns.length :=
  ((e.2.1 : ZMod p),fun i => coefficient p (e.2.2,columns.get i))

def SparseHolds (e : Equation) (values : ℕ → ZMod p) : Prop :=
  (e.2.2.map (fun t => (t.2 : ZMod p)*values t.1)).sum=(e.2.1 : ZMod p)

theorem row_canonical (e : Equation) (columns : List ℕ) :
    row p (e,columns)=FiniteFieldRowMachine.canonical (vectorEquation p columns e) := by
  apply Prod.ext
  · rfl
  · exact (List.ofFn_getElem_eq_map columns (fun col => coefficient p (e.2.2,col))).symm

theorem matrix_canonical (data : Output) : matrix p data=
    ((equations p data).map (vectorEquation p data.1)).map FiniteFieldRowMachine.canonical := by
  simp only [matrix,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e he
  exact row_canonical p e data.1

theorem solve_eq_true_iff_matrix (data : Output) : solve p data=true ↔
    Satisfiable ((equations p data).map (vectorEquation p data.1)) := by
  have hm : data.1.map (fun _ => ())=List.replicate data.1.length () := by simp
  rw [solve,hm,matrix_canonical]
  exact FiniteFieldRowMachine.solve_canonical _

private theorem indicator_sum (columns : List ℕ) (hn : columns.Nodup) (column : ℕ)
    (hm : column∈columns) (a : ZMod p) (values : ℕ → ZMod p) :
    (columns.map (fun j => if column=j then a*values j else 0)).sum=a*values column := by
  induction columns with
  | nil => simp at hm
  | cons c columns ih =>
    obtain ⟨hc,ht⟩:=List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with rfl|hm
    · have hz : (columns.map (fun j => if column=j then a*values j else 0)).sum=0 := by
        apply List.sum_eq_zero
        intro u hu
        obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hu
        exact if_neg (show column≠j from fun he => hc (he.symm ▸ hj))
      simp only [List.map_cons,List.sum_cons,ite_true,hz,add_zero]
    · have hne : column≠c := by intro h;exact hc (h ▸ hm)
      simp only [List.map_cons,List.sum_cons,if_neg hne,zero_add]
      exact ih ht hm

theorem coefficient_dot (terms : List SparseTerm) (columns : List ℕ) (hn : columns.Nodup)
    (hterms : ∀ t∈terms,t.1∈columns) (values : ℕ → ZMod p) :
    (columns.map (fun col => coefficient p (terms,col)*values col)).sum=
      (terms.map (fun t => (t.2 : ZMod p)*values t.1)).sum := by
  induction terms with
  | nil => simp [coefficient]
  | cons t terms ih =>
    have ht:=hterms t List.mem_cons_self
    have hrest : ∀ u∈terms,u.1∈columns := fun u hu => hterms u (List.mem_cons_of_mem _ hu)
    simp only [coefficient,List.map_cons,List.sum_cons,add_mul,List.sum_map_add]
    have hone : (columns.map (fun col => contribution p (t,col)*values col)).sum=(t.2 : ZMod p)*values t.1 := by
      simpa only [contribution,ite_mul,zero_mul] using indicator_sum p columns hn t.1 ht (t.2 : ZMod p) values
    rw [hone]
    exact congrArg (fun v => (t.2 : ZMod p)*values t.1+v) (ih hrest)

theorem vectorEquation_holds_iff (columns : List ℕ) (hn : columns.Nodup) (e : Equation)
    (he : ∀ t∈e.2.2,t.1∈columns) (values : ℕ → ZMod p) :
    Holds (vectorEquation p columns e) (fun i => values (columns.get i)) ↔ SparseHolds p e values := by
  have hsum : (∑ i : Fin columns.length,coefficient p (e.2.2,columns.get i)*values (columns.get i))=
      (e.2.2.map (fun t => (t.2 : ZMod p)*values t.1)).sum := by
    calc
      _=(List.ofFn (fun i : Fin columns.length => coefficient p (e.2.2,columns.get i)*values (columns.get i))).sum := List.sum_ofFn.symm
      _=(columns.map (fun col => coefficient p (e.2.2,col)*values col)).sum :=
        congrArg List.sum (List.ofFn_getElem_eq_map columns (fun col => coefficient p (e.2.2,col)*values col))
      _=_ := coefficient_dot p e.2.2 columns hn he values
  change (∑ i : Fin columns.length,coefficient p (e.2.2,columns.get i)*values (columns.get i))=(e.2.1 : ZMod p) ↔ _
  rw [hsum]
  rfl

theorem solve_eq_true_iff (data : Output) (hn : data.1.Nodup)
    (hterms : ∀ e∈equations p data,∀ t∈e.2.2,t.1∈data.1) :
    solve p data=true ↔ ∃ values : ℕ → ZMod p,∀ e∈equations p data,SparseHolds p e values := by
  rw [solve_eq_true_iff_matrix]
  constructor
  · rintro ⟨x,hx⟩
    let values : ℕ → ZMod p := Function.extend data.1.get x (fun _ => 0)
    have hv (i : Fin data.1.length) : values (data.1.get i)=x i :=
      (List.nodup_iff_injective_get.mp hn).extend_apply x (fun _ => 0) i
    refine ⟨values,?_⟩
    intro e he
    apply (vectorEquation_holds_iff p data.1 hn e (hterms e he) values).mp
    have h:=hx _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    simpa only [hv] using h
  · rintro ⟨values,hvalues⟩
    refine ⟨fun i => values (data.1.get i),?_⟩
    intro r hr
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hr
    exact (vectorEquation_holds_iff p data.1 hn e (hterms e he) values).mpr (hvalues e he)

end ImpDichotomy.Complexity.PrimeSparseMatrixMachine
