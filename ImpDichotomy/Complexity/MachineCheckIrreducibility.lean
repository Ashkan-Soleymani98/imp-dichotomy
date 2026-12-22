import ImpDichotomy.Complexity.MachineIrreducibilitySelection
import ImpDichotomy.Complexity.MachineScopedFeasibility
import ImpDichotomy.Complexity.MachineCycleConsistency

/-! # Actual irreducibility checker from an explicit recursive machine

The only computational parameter is a total actual finite-TM2 program on
raw scoped arrays, with its checked polynomial bound. Feasibility, empty
domains, fibre queries, answer subsets and the first proper restriction all
use genuine machines. Returning ok means irreducible under the separately
proved source hypotheses; this checker is not a complete CSP SAT decider.
-/

namespace ImpDichotomy.Complexity.IrreducibilityCheckerMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {k m n : ℕ}

abbrev Result := CycleConsistencyMachine.Result (D := D)
abbrev resultEncoding := CycleConsistencyMachine.resultEncoding (D := D)

def finish (selected : CycleSelectionMachine.Selected (D := D)) : Result (D := D) :=
  if selected.1 then if selected.2.2=∅ then (true,(false,(0,∅))) else (false,selected)
  else (false,(false,(0,∅)))

noncomputable def finishComputableInPolyTime :
    TM2ComputableInPolyTime (CycleSelectionMachine.encoding (D := D)) (resultEncoding (D := D)) finish := by
  let ein:=CycleSelectionMachine.encoding (D := D)
  have hflag := productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hs := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hempty := MachineComposition.comp hs (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (fun S : Finset D => decide (S=∅)))
  have hno := constantEncodedComputableInPolyTime ein (resultEncoding (D := D)) (true,(false,(0,∅)))
  have hok := constantEncodedComputableInPolyTime ein (resultEncoding (D := D)) (false,(false,(0,∅)))
  have hreduce := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime ein finEncodingBoolBool false) (idComputableInPolyTime ein)
  have hinside := ConditionalMachine.branchComputableInPolyTime ein (resultEncoding (D := D)) .separator hempty hno hreduce
  simpa only [Function.comp_def,finish,ein,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime ein (resultEncoding (D := D)) .separator hflag hinside hok

noncomputable def check (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Result (D := D) :=
  if ScopedFeasibilityMachine.rejects raw then (true,(false,(0,∅))) else
    finish (IrreducibilitySelectionMachine.select domain w solve raw)

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) (check domain w solve) := by
  have hselected := MachineComposition.comp (IrreducibilitySelectionMachine.computableInPolyTime domain w solve hsolve)
    (finishComputableInPolyTime (D := D))
  exact ConditionalMachine.branchComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) .separator
    (ScopedFeasibilityMachine.computableInPolyTime (D := D))
    (constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) (true,(false,(0,∅)))) hselected

theorem check_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (answer : CSP.ScopedInstance (Fin n) D → Bool)
    (hanswer : ∀q : CSP.IrreducibilityQuery domain w P hP,∀a (ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))=answer (q.fiberInstance a ha)) :
    check domain w solve (ScopedInstanceMachine.canonical P)=
      CycleConsistencyMachine.codeResult (fun x : P.vars => x.val.val) (CSP.checkIrreducibility domain w P hP answer) := by
  rw [check,ScopedFeasibilityMachine.rejects,ScopedFeasibilityMachine.allFeasible_canonical,ScopedFeasibilityMachine.hasEmpty_canonical,
    IrreducibilitySelectionMachine.select_canonical domain w P hP solve answer hanswer]
  unfold CSP.checkIrreducibility
  cases hf : P.constraintsFeasibleCheck with
  | false => simp only [Bool.not_false,Bool.true_or,if_true,CycleConsistencyMachine.codeResult]
  | true =>
    cases he : (finiteScopeEnumeration P.vars).find? (fun x => decide (P.domains x.val=∅)) with
    | some x => simp only [Bool.not_true,Bool.false_or,Option.isSome_some,if_true,Bool.true_eq_false,if_false,CycleConsistencyMachine.codeResult]
    | none =>
      simp only [Bool.not_true,Bool.false_or,Option.isSome_none,Bool.false_eq_true,Bool.true_eq_false,if_false,
        CSP.irreducibilityValueTables,List.find?_map,Function.comp_def]
      cases hq : (CSP.irreducibilityQueries domain w P hP).find? (fun q => decide (q.values answer≠P.domains q.variable.val)) with
      | none => simp only [Option.map_none,finish,Bool.false_eq_true,if_false,CycleConsistencyMachine.codeResult]
      | some q =>
        simp only [Option.map_some,finish,if_true]
        by_cases hv : q.values answer=∅ <;> simp only [hv,if_true,if_false,CycleConsistencyMachine.codeResult]

end ImpDichotomy.Complexity.IrreducibilityCheckerMachine
