import ImpDichotomy.Complexity.MachineConsistencyTuples
import ImpDichotomy.Complexity.ConsistencyPinLemmas

namespace ImpDichotomy.Complexity.ConsistencyTupleMachine

open Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {Γ : Language D} {n : ℕ}

theorem check_admissible (c : Constraint Γ (Fin n)) (domains : CSP.Domains (Fin n) D)
    (a : Fin (Γ.arity c.symbol) → D) :
    check (List.ofFn a,(List.ofFn (fun i => (c.scope i).val),(List.ofFn domains,[])))=true ↔
      CSP.TupleAdmissible c domains a := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true]
  simp only [List.length_ofFn,decide_true,true_and,domainsCheck_ofFn,pins,scopePins_ofFn,List.append_nil,
    PinConsistencyMachine.check_eq_true_iff,ConsistencyPins.ofFn_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h i j hij
    exact h i j (congrArg Fin.val hij)
  · intro h i j hij
    exact h i j (Fin.ext hij)

theorem check_supported (c : Constraint Γ (Fin n)) (domains : CSP.Domains (Fin n) D)
    (a : Fin (Γ.arity c.symbol) → D) (x : Fin n) (b : D) :
    check (List.ofFn a,(List.ofFn (fun i => (c.scope i).val),(List.ofFn domains,[(x.val,b)])))=true ↔
      CSP.TupleAdmissible c domains a ∧ (∀i,c.scope i=x → a i=b) := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true]
  simp only [List.length_ofFn,decide_true,true_and,domainsCheck_ofFn,pins,scopePins_ofFn,
    PinConsistencyMachine.check_eq_true_iff,ConsistencyPins.ofFn_append_singleton_iff]
  constructor
  · rintro ⟨hdom,hrep,hvalue⟩
    exact ⟨⟨hdom,fun i j hij => hrep i j (congrArg Fin.val hij)⟩,fun i hi => hvalue i (congrArg Fin.val hi)⟩
  · rintro ⟨⟨hdom,hrep⟩,hvalue⟩
    exact ⟨hdom,fun i j hij => hrep i j (Fin.ext hij),fun i hi => hvalue i (Fin.ext hi)⟩

end ImpDichotomy.Complexity.ConsistencyTupleMachine
