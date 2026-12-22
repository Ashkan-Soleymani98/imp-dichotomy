import ImpDichotomy.Complexity.MachineTableauLanguage

/-!
# Actual finite CSP instances for local verifier tableaux

The variable layout has one control/state variable per row and one column
variable per row/position. Sort constraints and literal local-rule atoms
give exactly the finite tableaux satisfying the checked transition rules.
-/

namespace ImpDichotomy.Complexity.TableauCSP

open Turing TM2Micro

abbrev Var (H T : ℕ) := Fin (T+1) ⊕ (Fin (T+1) × Fin (H+1))

def stateVar {H T : ℕ} (t : Fin (T+1)) : Var H T := .inl t
def columnVar {H T : ℕ} (t : Fin (T+1)) (i : Fin (H+1)) : Var H T := .inr (t,i)

noncomputable def structuralInstance (tm : FinTM2) (H T : ℕ) : Instance (language tm) (Var H T) :=
  (family (fun t : Fin (T+1) => atom tm .control ![stateVar t])).append
  ((grid (fun (t : Fin (T+1)) (i : Fin (H+1)) => atom tm .column ![columnVar t i])).append
  ((family (fun t : Fin T => atom tm .stateStep
    ![stateVar t.castSucc,columnVar t.castSucc 0,stateVar t.succ])).append
  ((grid (fun (t : Fin T) (i : Fin H) => atom tm (.cellStep (decide (i.val=0)))
    ![stateVar t.castSucc,columnVar t.castSucc ⟨i.val-1,by omega⟩,columnVar t.castSucc i.castSucc,
      columnVar t.castSucc ⟨i.val+1,by omega⟩,columnVar t.succ i.castSucc])).append
  (family (fun t : Fin (T+1) => atom tm .blank ![columnVar t (Fin.last H)])))))

def assignmentOf (tm : FinTM2) {H T : ℕ} (P : FiniteTableau tm H T) : Var H T → Value tm
  | .inl t => .inl (P.state t)
  | .inr (t,i) => .inr (P.column t i)

theorem structural_assignment_solutions (tm : FinTM2) {H T : ℕ} (P : FiniteTableau tm H T) :
    assignmentOf tm P ∈ (structuralInstance tm H T).Solutions ↔ (P.unpack tm).WellFormed tm.m := by
  unfold structuralInstance
  simp only [Instance.mem_solutions_append, family_solutions, grid_solutions, atom_satisfied_iff]
  constructor
  · rintro ⟨_,_,hs,hc,hb⟩
    refine ⟨?_,?_,?_⟩
    · intro t
      exact hs t
    · intro t i
      exact hc t i
    · intro t
      exact (holds_blank tm (P.column t (Fin.last H))).mp (hb t)
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro t
      exact holds_control tm (P.state t)
    · intro t i
      exact holds_column tm (P.column t i)
    · exact h.1
    · exact h.2.1
    · intro t
      exact (holds_blank tm (P.column t (Fin.last H))).mpr (h.2.2 t)

theorem structural_solution_is_tableau (tm : FinTM2) {H T : ℕ} (assignment : Var H T → Value tm)
    (h : assignment ∈ (structuralInstance tm H T).Solutions) :
    ∃ P : FiniteTableau tm H T, (P.unpack tm).WellFormed tm.m ∧ assignment = assignmentOf tm P := by
  classical
  have hraw := h
  unfold structuralInstance at h
  simp only [Instance.mem_solutions_append, family_solutions, grid_solutions, atom_satisfied_iff] at h
  have hstates (t : Fin (T+1)) : ∃ c : PackedControl tm, assignment (stateVar t) = Sum.inl c := h.1 t
  have hcolumns (t : Fin (T+1)) (i : Fin (H+1)) :
      ∃ c : PackedColumn tm, assignment (columnVar t i) = Sum.inr c := h.2.1 t i
  choose state hstate using hstates
  choose column hcolumn using hcolumns
  let P : FiniteTableau tm H T := ⟨state,column⟩
  have heq : assignment = assignmentOf tm P := by
    funext x
    cases x with
    | inl t => exact hstate t
    | inr p => exact hcolumn p.1 p.2
  refine ⟨P,?_,heq⟩
  apply (structural_assignment_solutions tm P).mp
  rw [← heq]
  exact hraw

theorem structural_satisfiable_iff (tm : FinTM2) (H T : ℕ) :
    (structuralInstance tm H T).Solutions.Nonempty ↔
      ∃ P : FiniteTableau tm H T, (P.unpack tm).WellFormed tm.m := by
  constructor
  · rintro ⟨assignment,h⟩
    obtain ⟨P,hP,_⟩ := structural_solution_is_tableau tm assignment h
    exact ⟨P,hP⟩
  · rintro ⟨P,hP⟩
    exact ⟨assignmentOf tm P,(structural_assignment_solutions tm P).mpr hP⟩

theorem variable_count (H T : ℕ) : Fintype.card (Var H T) = (T+1) * (H+2) := by
  simp [Var]
  ring

end ImpDichotomy.Complexity.TableauCSP
