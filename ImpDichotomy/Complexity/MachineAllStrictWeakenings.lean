import ImpDichotomy.Complexity.MachineAllLocalWeakenings

/-! # Actual simultaneous strict-weakening instance writer

The output retains the declared variables and current domains. Every source
clause is replaced by the complete finite list of its compatible strict local
weakenings, instantiated at its actual names. The construction is a concrete
polynomial-time TM2 program, also on malformed input.
-/

namespace ImpDichotomy.Complexity.LocalWeakeningMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R m : ℕ}

noncomputable def strictAvailable (w : (Fin m→D)→D)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    List (ScopedTableMachine.ConstraintData (D := D)) :=
  raw.2.2.flatMap (fun c => write (R := R) w (c,raw.2.1))

noncomputable def strictAvailableComputableInPolyTime (w : (Fin m→D)→D) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (PartitionEdgeMachine.constraintsEncoding (D := D)) (strictAvailable (R := R) w) := by
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D))
      (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hd)
    (encodedListMapWithContextComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D))
      (PartitionEdgeMachine.constraintsEncoding (D := D)) (DomainTableMachine.encoding (D := D))
      (write (R := R) w) (computableInPolyTime w))
  simpa only [List.flatMap,Function.comp_def] using MachineComposition.comp hm
    (ListFlattenMachine.computableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)))

noncomputable def simultaneousStrict (w : (Fin m→D)→D)
    (raw : ScopedInstanceMachine.Data (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  (raw.1,(raw.2.1,strictAvailable (R := R) w raw))

noncomputable def simultaneousStrictComputableInPolyTime (w : (Fin m→D)→D) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (ScopedInstanceMachine.encoding (D := D)) (simultaneousStrict (R := R) w) := by
  have hv := productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D))
      (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D))
      (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd (strictAvailableComputableInPolyTime w))

theorem strictAvailable_length_le (w : (Fin m→D)→D)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    (strictAvailable (R := R) w raw).length≤raw.2.2.length*recipeBound D R := by
  have hlist (cs : List (ScopedTableMachine.ConstraintData (D := D))) :
      (cs.flatMap (fun c => write (R := R) w (c,raw.2.1))).length≤cs.length*recipeBound D R := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc := write_length_le (R := R) w (c,raw.2.1)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  exact hlist _

end ImpDichotomy.Complexity.LocalWeakeningMachine
