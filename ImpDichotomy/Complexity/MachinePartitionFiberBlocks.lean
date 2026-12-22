import ImpDichotomy.Complexity.MachineFinitePartitions

/-! # Actual matching-label fibre blocks

The fixed finite operation computes the union of target blocks whose label
contains the pinned root value. On actual padded partitions there is exactly
one such label, so the result is the source classOf-selected block. No chosen
representative or arithmetic operation on an unbounded label enters control.
-/

namespace ImpDichotomy.Complexity.PartitionFiberBlockMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k t : ℕ}

def encoding := ProductMachine.encoding (FinitePartitionMachine.encoding (D := D) (k := k))
  (ProductMachine.encoding (FinitePartitionMachine.encoding (D := D) (k := k)) (singletonEncoding D))

def block (data : FinitePartitionMachine.Code D k × (FinitePartitionMachine.Code D k × D)) : Finset D :=
  Finset.univ.filter (fun b => ∃i : Fin k,data.2.2∈data.1 i ∧ b∈data.2.1 i)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D) (k := k)) (DomainTableMachine.elementEncoding (D := D)) block :=
  FiniteEncodedFunctionMachine.computableInPolyTime (encoding (D := D) (k := k))
    (DomainTableMachine.elementEncoding (D := D)) (∅ : Finset D) ∅ block

theorem block_canonical {A B : Finset D} (F : CSP.FinitePartition A t) (G : CSP.FinitePartition B t)
    (htk : t≤k) (a : D) (ha : a∈A) :
    block (FinitePartitionMachine.pad F htk,(FinitePartitionMachine.pad G htk,a))=G.blocks (F.classOf a ha) := by
  apply Finset.ext
  intro b
  simp only [block,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hiF,hiG⟩
    by_cases hi : i.val<t
    · simp only [FinitePartitionMachine.pad,dif_pos hi] at hiF hiG
      have he:=F.classOf_eq ha hiF
      simpa only [he] using hiG
    · simp only [FinitePartitionMachine.pad,dif_neg hi,Finset.notMem_empty] at hiF
  · intro hb
    let i : Fin k := ⟨(F.classOf a ha).val,(F.classOf a ha).isLt.trans_le htk⟩
    refine ⟨i,?_,?_⟩
    · simpa only [FinitePartitionMachine.pad,i,dif_pos (F.classOf a ha).isLt] using F.mem_classOf a ha
    · simpa only [FinitePartitionMachine.pad,i,dif_pos (F.classOf a ha).isLt] using hb

end ImpDichotomy.Complexity.PartitionFiberBlockMachine
