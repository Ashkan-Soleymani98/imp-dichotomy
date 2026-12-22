import ImpDichotomy.Complexity.MachineCycleDomains
import ImpDichotomy.Complexity.MachineFindFirst

/-! # Actual first domain reduction in finite vertex order -/

namespace ImpDichotomy.Complexity.CycleSelectionMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Selected := Bool × (ℕ × Finset D)
def encoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
def entryEncoding := ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
  (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))

def entry (data : Finset D × (ℕ × List (Finset D))) : Selected (D := D) :=
  (decide (data.1≠DomainTableMachine.lookup data.2),(data.2.1,data.1))

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D)) (encoding (D := D)) entry := by
  have hs := productFirstTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.encoding (D := D)))
  have hx := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.encoding (D := D)))
  have hold := MachineComposition.comp ht (DomainTableMachine.lookupComputableInPolyTime (D := D))
  have hne := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hold)
    (FinitePredicateMachine.computableInPolyTime (ProductMachine.encoding (DomainTableMachine.elementEncoding (D := D))
      (DomainTableMachine.elementEncoding (D := D))) (fun p : Finset D × Finset D => decide (p.1≠p.2)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hne
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hs)

def choices (data : List (Finset D) × List (Finset D)) : List (Selected (D := D)) :=
  IndexedContextMapMachine.mapFrom entry data.2 0 data.1

noncomputable def choicesComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D)))
      (FoldMachine.listEncoding (encoding (D := D))) choices :=
  IndexedContextMapMachine.computableInPolyTime (DomainTableMachine.elementEncoding (D := D))
    (encoding (D := D)) (DomainTableMachine.encoding (D := D)) entry entryComputableInPolyTime

def select (data : List (Finset D) × List (Finset D)) : Selected (D := D) :=
  (FindFirstMachine.select Prod.fst (false,(0,∅)) (choices data)).2

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (DomainTableMachine.encoding (D := D)))
      (encoding (D := D)) select := by
  have hpred := productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hf := MachineComposition.comp choicesComputableInPolyTime
    (FindFirstMachine.computableInPolyTime (encoding (D := D)) (false,(0,∅)) Prod.fst hpred)
  exact MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool (encoding (D := D)))

omit [Fintype D] [DecidableEq D] in
theorem select_map {X A : Type} (xs : List X) (predicate : X → Bool) (f : X → A) (fallback : A) :
    (FindFirstMachine.select Prod.fst (false,fallback) (xs.map (fun x => (predicate x,f x)))).2=
      match xs.find? predicate with | none => (false,fallback) | some x => (true,f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : predicate x <;>
      simp only [List.map_cons,FindFirstMachine.select,List.find?_cons,h,Bool.false_eq_true,ite_false,ite_true,ih]

omit [Fintype D] in
theorem select_canonical {n : ℕ} (new old : CSP.Domains (Fin n) D) :
    select (List.ofFn new,List.ofFn old)=
      match (List.finRange n).find? (fun x => decide (new x≠old x)) with
      | none => (false,(0,∅))
      | some x => (true,(x.val,new x)) := by
  rw [select,choices,RationalRowMachine.mapFrom_ofFn]
  simp only [entry,Nat.zero_add]
  simp only [DomainTableMachine.lookup_ofFn]
  rw [List.ofFn_eq_map]
  convert select_map (List.finRange n) (fun x => decide (new x≠old x)) (fun x => (x.val,new x)) (0,∅) using 1
  cases (List.finRange n).find? (fun x => decide (new x≠old x)) <;> rfl

end ImpDichotomy.Complexity.CycleSelectionMachine
