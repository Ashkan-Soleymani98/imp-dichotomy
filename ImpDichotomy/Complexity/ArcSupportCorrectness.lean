import ImpDichotomy.Complexity.MachineArcSupport
import ImpDichotomy.Complexity.ConsistencyTupleCorrectness

/-! # Exact source semantics of the actual support and feasibility machines -/

namespace ImpDichotomy.Complexity.ArcSupportMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {Γ : Language D} {n : ℕ}

theorem feasible_canonical (c : Constraint Γ (Fin n)) (domains : CSP.Domains (Fin n) D) :
    feasible Γ (BinaryInput.Unbounded.eraseConstraint c,List.ofFn domains)=CSP.constraintFeasibleCheck c domains := by
  apply Bool.eq_iff_iff.mpr
  unfold feasible existsTuple
  change (tuples Γ c.symbol.val).any (fun values => ConsistencyTupleMachine.check
    (values,(List.ofFn (fun i => (c.scope i).val),(List.ofFn domains,[]))))=true ↔ _
  rw [tuples_name]
  simp only [table,List.any_map,Function.comp_def,List.any_eq_true,Finset.mem_toList,
    ConsistencyTupleMachine.check_admissible,CSP.constraintFeasibleCheck,decide_eq_true_eq]

theorem supported_canonical (c : Constraint Γ (Fin n)) (domains : CSP.Domains (Fin n) D) (x : Fin n) (b : D) :
    existsTuple Γ (BinaryInput.Unbounded.eraseConstraint c,(List.ofFn domains,[(x.val,b)]))=
      decide (∃a∈Γ.table c.symbol,CSP.TupleAdmissible c domains a ∧ ∀i,c.scope i=x → a i=b) := by
  apply Bool.eq_iff_iff.mpr
  unfold existsTuple
  change (tuples Γ c.symbol.val).any (fun values => ConsistencyTupleMachine.check
    (values,(List.ofFn (fun i => (c.scope i).val),(List.ofFn domains,[(x.val,b)]))))=true ↔ _
  rw [tuples_name]
  simp only [table,List.any_map,Function.comp_def,List.any_eq_true,Finset.mem_toList,
    ConsistencyTupleMachine.check_supported,decide_eq_true_eq]

theorem supports_canonical (c : Constraint Γ (Fin n)) (domains : CSP.Domains (Fin n) D) (x : Fin n) (b : D) :
    supports Γ (BinaryInput.Unbounded.eraseConstraint c,(x.val,(b,List.ofFn domains)))=CSP.supportCheck c domains x b := by
  have hocc : x.val∈List.ofFn (fun i => (c.scope i).val) ↔ ∃i,c.scope i=x := by
    simp only [List.mem_ofFn,Fin.ext_iff]
  unfold supports
  change (if x.val∈List.ofFn (fun i => (c.scope i).val) then
    existsTuple Γ (BinaryInput.Unbounded.eraseConstraint c,(List.ofFn domains,[(x.val,b)])) else true)=_
  simp only [hocc,supported_canonical,CSP.supportCheck]

end ImpDichotomy.Complexity.ArcSupportMachine
