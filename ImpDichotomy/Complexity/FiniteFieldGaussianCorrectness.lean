import ImpDichotomy.CSP.FiniteFieldColumnElimination
import ImpDichotomy.Complexity.MachineRationalRows

/-! # Exact feasibility of the checked finite-field Gaussian machine -/

namespace ImpDichotomy.Complexity.FiniteFieldRowMachine

open CSP.FiniteFieldColumnElimination
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

def canonical (r : Equation F n) : RowData F := (r.1,List.ofFn r.2)

@[simp]
theorem head_canonical (r : Equation F (n+1)) : head (canonical r).2=r.2 0 := by
  simp only [canonical,List.ofFn_succ,head,List.getElem?_cons_zero,Option.getD_some]

theorem cancel_canonical (r p : Equation F (n+1)) :
    cancel (canonical r,canonical p)=canonical (eliminate p r) := by
  simp only [cancel,factor,canonical,List.ofFn_succ,List.tail_cons,head,List.getElem?_cons_zero,Option.getD_some]
  rw [RationalRowMachine.mapFrom_ofFn]
  apply Prod.ext
  · rfl
  · apply congrArg List.ofFn
    funext i
    simp only [entry,Nat.zero_add,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,eliminate]

theorem cancel_default_canonical (r : Equation F (n+1)) :
    cancel (canonical r,(0,[]))=canonical (drop r) := by
  simp only [cancel,factor,canonical,List.ofFn_succ,List.tail_cons,head,List.getElem?_cons_zero,
    List.getElem?_nil,Option.getD_none,Option.getD_some,inv_zero,mul_zero,zero_mul,sub_zero,List.tail_nil]
  rw [RationalRowMachine.mapFrom_ofFn]
  apply Prod.ext
  · rfl
  · apply congrArg List.ofFn
    funext i
    simp only [entry,List.getElem?_nil,Option.getD_none,mul_zero,sub_zero,drop]

theorem pivot_cases (rows : List (RowData F)) :
    (pivot rows∈rows ∧ head (pivot rows).2≠0) ∨
      (pivot rows=(0,[]) ∧ ∀ r∈rows,head r.2=0) := by
  unfold pivot
  induction rows with
  | nil => exact Or.inr ⟨rfl,by simp⟩
  | cons r rows ih =>
    by_cases hr : nonzeroHead r=true
    · rw [FindFirstMachine.select,if_pos hr]
      exact Or.inl ⟨by simp,by simpa only [nonzeroHead,decide_eq_true_eq] using hr⟩
    · rw [FindFirstMachine.select,if_neg hr]
      have hz : head r.2=0 := by simpa only [nonzeroHead,decide_eq_true_eq,not_not] using hr
      rcases ih with ⟨hm,hn⟩|⟨hp,hall⟩
      · exact Or.inl ⟨List.mem_cons_of_mem _ hm,hn⟩
      · exact Or.inr ⟨hp,by intro u hu;rcases List.mem_cons.mp hu with rfl|hu;exact hz;exact hall u hu⟩

theorem finish_canonical_zero (rows : List (Equation F 0)) :
    finish (rows.map canonical)=true ↔ Satisfiable rows := by
  simp only [finish,List.all_map,Function.comp_def,canonical,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨Fin.elim0,?_⟩
    intro r hr
    simpa only [Holds,Fin.sum_univ_zero] using (h r hr).symm
  · rintro ⟨x,hx⟩ r hr
    have h : (0 : F)=r.1 := by simpa only [Holds,Fin.sum_univ_zero] using hx r hr
    exact h.symm

theorem solve_canonical (rows : List (Equation F n)) :
    solve (List.replicate n (),rows.map canonical)=true ↔ Satisfiable rows := by
  induction n with
  | zero => exact finish_canonical_zero rows
  | succ n ih =>
    rw [List.replicate_succ,solve,FoldMachine.fold_cons]
    change finish (FoldMachine.fold step (List.replicate n ()) (advance (rows.map canonical)))=true ↔ _
    rcases pivot_cases (rows.map canonical) with ⟨hp,hp0⟩|⟨hp,hzero⟩
    · obtain ⟨p,hpmem,hpval⟩:=List.mem_map.mp hp
      have hadvance : advance (rows.map canonical)=(rows.map (eliminate p)).map canonical := by
        simp only [advance,List.map_map,Function.comp_def]
        apply List.map_congr_left
        intro r hr
        rw [←hpval,cancel_canonical]
      rw [hadvance]
      exact (ih (rows.map (eliminate p))).trans
        (satisfiable_eliminate_iff rows p hpmem (by simpa only [←hpval,head_canonical] using hp0))
    · have hadvance : advance (rows.map canonical)=(rows.map drop).map canonical := by
        simp only [advance,List.map_map,hp,Function.comp_def]
        apply List.map_congr_left
        intro r hr
        exact cancel_default_canonical r
      rw [hadvance]
      exact (ih (rows.map drop)).trans (satisfiable_drop_iff rows (fun r hr =>
        by simpa only [head_canonical] using hzero (canonical r) (List.mem_map.mpr ⟨r,hr,rfl⟩)))

end ImpDichotomy.Complexity.FiniteFieldRowMachine
