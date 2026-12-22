import ImpDichotomy.Complexity.MachineScopedFeasibility
import ImpDichotomy.CSP.SmallDomainBase

/-! # Actual binary base solver for maximum domain size at most one

The total machine checks every supplied scoped table and every active domain.
Its correctness covers false nullaries, unused empty domains, empty current
scopes and empty carriers without any nonemptiness assumption.
-/

namespace ImpDichotomy.Complexity.ScopedBaseCaseMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def check (raw : ScopedInstanceMachine.Data (D := D)) : Bool := !ScopedFeasibilityMachine.rejects raw

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool check :=
  MachineComposition.comp (ScopedFeasibilityMachine.computableInPolyTime (D := D)) booleanNotComputableInPolyTime

theorem hasEmpty_false_canonical (P : CSP.ScopedInstance (Fin n) D) :
    ScopedFeasibilityMachine.hasEmpty (ScopedInstanceMachine.canonical P)=false ↔ ∀x∈P.vars,(P.domains x).Nonempty := by
  simp only [ScopedFeasibilityMachine.hasEmpty,ScopedInstanceMachine.canonical,ScopedTableMachine.scopeData,
    List.any_map,Function.comp_def,ScopedFeasibilityMachine.emptyAt,DomainTableMachine.lookup_ofFn,List.any_eq_false,decide_eq_true_eq]
  constructor
  · intro h x hx
    exact Finset.nonempty_iff_ne_empty.mpr (h ⟨x,hx⟩ (finiteScopeEnumeration_complete _ _))
  · intro h x _
    exact Finset.nonempty_iff_ne_empty.mp (h x.val x.property)

theorem check_canonical (P : CSP.ScopedInstance (Fin n) D) (hsmall : P.maxDomainSize≤1) :
    check (ScopedInstanceMachine.canonical P)=true ↔ ∃φ,φ∈P.Solutions := by
  rw [check,ScopedFeasibilityMachine.rejects,Bool.not_or,Bool.not_not,Bool.and_eq_true,
    ScopedFeasibilityMachine.allFeasible_canonical,CSP.ScopedInstance.constraintsFeasibleCheck_iff,
    Bool.not_eq_true',hasEmpty_false_canonical]
  exact (P.solutions_nonempty_iff_of_maxDomainSize_le_one hsmall).symm

end ImpDichotomy.Complexity.ScopedBaseCaseMachine
