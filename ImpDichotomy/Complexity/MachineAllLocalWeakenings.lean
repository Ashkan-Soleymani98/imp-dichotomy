import ImpDichotomy.Complexity.MachineLocalWeakening
import ImpDichotomy.Complexity.MachineListFlatten

/-! # Actual linear-size initial pool of all bounded local weaker predicates -/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Turing Computability MachineComposition LocalWeakeningCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {R m : ℕ}

def recipeBound (D : Type) [Fintype D] (R : ℕ) : ℕ :=
  Finset.univ.sup (fun arity : Fin (R+1) => Fintype.card (Recipe D arity.val))

theorem catalogue_length_le (w : (Fin m→D)→D) (data : Data D R) :
    (LocalWeakeningCatalogue.all w data).length≤recipeBound D R := by
  classical
  have hfilter := List.length_filter_le (fun recipe : Recipe D data.1.val => decide (IsWeakening w data recipe))
    (Finset.univ : Finset (Recipe D data.1.val)).toList
  simp only [Finset.length_toList,Finset.card_univ] at hfilter
  exact hfilter.trans (Finset.le_sup (f := fun arity : Fin (R+1) => Fintype.card (Recipe D arity.val))
    (Finset.mem_univ data.1))

theorem strict_catalogue_length_le (w : (Fin m→D)→D) (data : Data D R) :
    (LocalWeakeningCatalogue.strict w data).length≤recipeBound D R := by
  classical
  have hfilter := List.length_filter_le (fun recipe : Recipe D data.1.val => decide (IsStrictWeakening w data recipe))
    (Finset.univ : Finset (Recipe D data.1.val)).toList
  simp only [Finset.length_toList,Finset.card_univ] at hfilter
  exact hfilter.trans (Finset.le_sup (f := fun arity : Fin (R+1) => Fintype.card (Recipe D arity.val))
    (Finset.mem_univ data.1))

theorem write_length_le (w : (Fin m→D)→D)
    (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D)) :
    (write (R := R) w input).length≤recipeBound D R := by
  simpa only [write,LocalWeakeningCatalogue.writeStrict,List.length_map] using
    strict_catalogue_length_le w (classify (R := R) input)

noncomputable def writeAll (w : (Fin m→D)→D)
    (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D)) :
    List (ScopedTableMachine.ConstraintData (D := D)) :=
  (LocalWeakeningCatalogue.write w (classify (R := R) input)).map (fun recipe => instantiate (recipe,input.1.1))

noncomputable def allComputableInPolyTime (w : (Fin m→D)→D) :
    TM2ComputableInPolyTime (inputEncoding (D := D))
      (PartitionEdgeMachine.constraintsEncoding (D := D)) (writeAll (R := R) w) := by
  have hk := classifyComputableInPolyTime (D := D) (R := R)
  have he := MachineComposition.comp hk (finiteInputFunctionComputableInPolyTime
    (PartitionEdgeMachine.constraintsEncoding (D := D)) .separator (LocalWeakeningCatalogue.write w))
  have hc := productFirstTotalComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding (ScopedTableMachine.tableEncoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator he hs)
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
      (ScopedTableMachine.constraintEncoding (D := D)) FiniteSupportMachine.encoding instantiate instantiateComputableInPolyTime)

theorem writeAll_length_le (w : (Fin m→D)→D)
    (input : ScopedTableMachine.ConstraintData (D := D)×List (Finset D)) :
    (writeAll (R := R) w input).length≤recipeBound D R := by
  simpa only [writeAll,LocalWeakeningCatalogue.write,List.length_map] using
    catalogue_length_le w (classify (R := R) input)

noncomputable def available (w : (Fin m→D)→D) (raw : ScopedInstanceMachine.Data (D := D)) :
    List (ScopedTableMachine.ConstraintData (D := D)) :=
  raw.2.2.flatMap (fun c => writeAll (R := R) w (c,raw.2.1))

noncomputable def availableComputableInPolyTime (w : (Fin m→D)→D) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (PartitionEdgeMachine.constraintsEncoding (D := D)) (available (R := R) w) := by
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D))
    (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (DomainTableMachine.encoding (D := D))
    (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd)
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
      (PartitionEdgeMachine.constraintsEncoding (D := D)) (DomainTableMachine.encoding (D := D))
      (writeAll (R := R) w) (allComputableInPolyTime w))
  simpa only [List.flatMap,Function.comp_def] using MachineComposition.comp hm
    (ListFlattenMachine.computableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)))

theorem available_length_le (w : (Fin m→D)→D) (raw : ScopedInstanceMachine.Data (D := D)) :
    (available (R := R) w raw).length≤raw.2.2.length*recipeBound D R := by
  have hlist (cs : List (ScopedTableMachine.ConstraintData (D := D))) :
      (cs.flatMap (fun c => writeAll (R := R) w (c,raw.2.1))).length≤cs.length*recipeBound D R := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc := writeAll_length_le (R := R) w (c,raw.2.1)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  exact hlist _

end ImpDichotomy.Complexity.LocalWeakeningMachine
