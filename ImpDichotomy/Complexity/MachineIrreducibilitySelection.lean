import ImpDichotomy.Complexity.MachineIrreducibilityValues
import ImpDichotomy.Complexity.MachineCycleSelection

/-! # Actual ordered selection of the first irreducibility reduction -/

namespace ImpDichotomy.Complexity.IrreducibilitySelectionMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k m n : ℕ}

noncomputable def candidate (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (data : IrreducibilityFiberMachine.Base (D := D) (k := k)) : CycleSelectionMachine.Selected (D := D) :=
  CycleSelectionMachine.entry (IrreducibilityValueMachine.possible solve data,(data.1.2,data.2.2.1))

noncomputable def candidateComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (IrreducibilityFiberMachine.baseEncoding (D := D) (k := k))
      (CycleSelectionMachine.encoding (D := D)) (candidate solve) := by
  have hq := productFirstTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
  have hx := MachineComposition.comp hq (productSecondTotalComputableInPolyTime (IrreducibilityRootMachine.rootEncoding (D := D) (k := k)) finEncodingNatBool)
  have hraw := productSecondTotalComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k)) (ScopedInstanceMachine.encoding (D := D))
  have ht := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (IrreducibilityValueMachine.computableInPolyTime solve hsolve)
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hd)) (CycleSelectionMachine.entryComputableInPolyTime (D := D))

noncomputable def candidates (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    List (CycleSelectionMachine.Selected (D := D)) :=
  (IrreducibilityQueryMachine.queries domain w raw).map (fun q => candidate solve (q,raw))

noncomputable def candidatesComputableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (FoldMachine.listEncoding (CycleSelectionMachine.encoding (D := D))) (candidates domain w solve) :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (IrreducibilityQueryMachine.computableInPolyTime domain w) (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))))
    (encodedListMapWithContextComputableInPolyTime (IrreducibilityQueryMachine.queryEncoding (D := D) (k := k))
      (CycleSelectionMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D))
      (candidate solve) (candidateComputableInPolyTime solve hsolve))

noncomputable def select (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    CycleSelectionMachine.Selected (D := D) :=
  (FindFirstMachine.select Prod.fst (false,(0,∅)) (candidates domain w solve raw)).2

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (CycleSelectionMachine.encoding (D := D)) (select domain w solve) := by
  have hp := productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hf := MachineComposition.comp (candidatesComputableInPolyTime domain w solve hsolve)
    (FindFirstMachine.computableInPolyTime (CycleSelectionMachine.encoding (D := D)) (false,(0,∅)) Prod.fst hp)
  exact MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool (CycleSelectionMachine.encoding (D := D)))

theorem candidates_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (answer : CSP.ScopedInstance (Fin n) D → Bool)
    (hanswer : ∀q : CSP.IrreducibilityQuery domain w P hP,∀a (ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))=answer (q.fiberInstance a ha)) :
    candidates domain w solve (ScopedInstanceMachine.canonical P)=
      (CSP.irreducibilityQueries domain w P hP).map (fun q =>
        (decide (q.values answer≠P.domains q.variable.val),(q.variable.val.val,q.values answer))) := by
  rw [candidates,IrreducibilityCallMachine.queryList_canonical domain w P hP,List.map_map]
  apply List.map_congr_left
  intro q _
  change CycleSelectionMachine.entry
    (IrreducibilityValueMachine.possible solve (IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),
      ((IrreducibilityQueryMachine.eraseQuery domain w P hP q).2,(ScopedInstanceMachine.canonical P).2.1))=_
  rw [IrreducibilityValueMachine.possible_canonical domain w P hP q solve answer (hanswer q)]
  simp only [CycleSelectionMachine.entry,ScopedInstanceMachine.canonical,IrreducibilityQueryMachine.eraseQuery,
    DomainTableMachine.lookup_ofFn,CSP.IrreducibilityQuery.variable]

theorem select_canonical (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : CSP.ScopedInstance (Fin n) D) (hP : P.IsOneConsistent)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (answer : CSP.ScopedInstance (Fin n) D → Bool)
    (hanswer : ∀q : CSP.IrreducibilityQuery domain w P hP,∀a (ha : a∈P.domains q.variable.val),
      solve (IrreducibilityFiberMachine.fiber ((IrreducibilityQueryMachine.eraseQuery domain w P hP q,ScopedInstanceMachine.canonical P),a))=answer (q.fiberInstance a ha)) :
    select domain w solve (ScopedInstanceMachine.canonical P)=
      match (CSP.irreducibilityQueries domain w P hP).find? (fun q => decide (q.values answer≠P.domains q.variable.val)) with
      | none => (false,(0,∅))
      | some q => (true,(q.variable.val.val,q.values answer)) := by
  rw [select,candidates_canonical domain w P hP solve answer hanswer]
  convert CycleSelectionMachine.select_map (CSP.irreducibilityQueries domain w P hP)
    (fun q => decide (q.values answer≠P.domains q.variable.val)) (fun q => (q.variable.val.val,q.values answer)) (0,∅) using 1
  cases (CSP.irreducibilityQueries domain w P hP).find? (fun q => decide (q.values answer≠P.domains q.variable.val)) <;> rfl

end ImpDichotomy.Complexity.IrreducibilitySelectionMachine
